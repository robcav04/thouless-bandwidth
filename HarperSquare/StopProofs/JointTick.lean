import HarperSquare.StopProofs.LocalAnalytic
import HarperSquare.StopProofs.MatrixAnalytic
import HarperSquare.StopProofs.TickAlgebra

noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Matrix
namespace HarperSquare.StopProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma matrix_star_analytic {m n : Type*} [Fintype m] [Fintype n]
    {A : E → Matrix m n ℂ} {x : E} (hA : AnalyticAt ℝ A x) :
    AnalyticAt ℝ (fun y => (A y).conjTranspose) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp
    (matrix_analytic_iff.mp hA j i)

lemma swap_analytic (f : Flux) {A : E → Block f} {x : E}
    (hA : AnalyticAt ℝ A x) : AnalyticAt ℝ (fun y => swap f (A y)) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  unfold swap
  split_ifs
  · exact analyticAt_const
  · exact matrix_analytic_iff.mp (matrix_star_analytic hA) i.2 j.2
  · exact matrix_analytic_iff.mp hA i.2 j.2

lemma blockU_analytic (f : Flux) {a : E → ℝ} {x : E} (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun y => blockU f (a y)) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  unfold blockU
  split_ifs
  · exact (phase_analytic _).comp ha
  · exact analyticAt_const
  · exact analyticAt_const

lemma blockV_analytic (f : Flux) {b : E → ℝ} {x : E} (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => blockV f (b y)) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  simp only [blockV, Matrix.diagonal_apply]
  split_ifs
  · exact (phase_analytic _).comp (analyticAt_const.add hb)
  · exact analyticAt_const

lemma pulse_joint_analytic (f : Flux) {A : E → Block f} {k : E → ℝ} {x : E}
    (hA : AnalyticAt ℝ A x) (hk : AnalyticAt ℝ k x) :
    AnalyticAt ℝ (fun y => pulse f (A y) (k y)) x := by
  have hh : AnalyticAt ℝ (fun y => k y/2) x := hk.div_const
  have hc := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp hh)
  have hs := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp hh)
  exact (hc.smul analyticAt_const).add
    ((hs.mul (analyticAt_const : AnalyticAt ℝ (fun _ : E => Complex.I) x)).smul
      (swap_analytic f hA))

lemma tick_joint_analytic (f : Flux) {a b k : E → ℝ} {x : E}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hk : AnalyticAt ℝ k x) :
    AnalyticAt ℝ (fun y => tick f (a y) (b y) (k y)) x := by
  exact matrix_mul_analytic
    (matrix_mul_analytic (pulse_joint_analytic f (blockU_analytic f ha) hk)
      (pulse_joint_analytic f (blockV_analytic f hb) hk)) analyticAt_const

/-- The momentum difference quotient, with the removable sine factor filled in. -/
def tickQuotient (f : Flux) (a b k : ℝ) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  ((Real.cos (k/2):ℂ)*(sineQuotient (k/2):ℂ)/2) •
    ((swap f (blockU f a)+swap f (blockV f b))*swap f 1) +
  (Complex.I*(Real.sin (k/2):ℂ)*(sineQuotient (k/2):ℂ)/2) •
    ((1+swap f (blockU f a)*swap f (blockV f b))*swap f 1)

lemma tickQuotient_zero (f : Flux) (a b : ℝ) :
    tickQuotient f a b 0 =
      (1/2:ℂ) • ((swap f (blockU f a)+swap f (blockV f b))*swap f 1) := by
  simp [tickQuotient, sineQuotient_zero]

lemma tickQuotient_identity (f : Flux) (a b k : ℝ) :
    (-Complex.I) • swap f 1+(k:ℂ) • tickQuotient f a b k=tick f a b k := by
  have hkd : (k:ℂ)*(sineQuotient (k/2):ℂ)=2*(Real.sin (k/2):ℂ) := by
    have h := sineQuotient_identity (k/2)
    exact_mod_cast (show k*sineQuotient (k/2)=2*Real.sin (k/2) by linarith)
  have hc : (Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2=1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k/2)
  have h1 : (k:ℂ)*((Real.cos (k/2):ℂ)*(sineQuotient (k/2):ℂ)/2)=
      (Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ) := by
    linear_combination (Real.cos (k/2):ℂ)/2*hkd
  have h2 : (k:ℂ)*(Complex.I*(Real.sin (k/2):ℂ)*(sineQuotient (k/2):ℂ)/2)=
      Complex.I*(Real.sin (k/2):ℂ)^2 := by
    linear_combination Complex.I*(Real.sin (k/2):ℂ)/2*hkd
  simp only [tickQuotient, smul_add, smul_smul, h1, h2, tick, pulse,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, Matrix.mul_assoc]
  linear_combination (norm := module)
    (Complex.I*hc) • swap f 1 +
    (((Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ))*Complex.I_sq) •
      (swap f (blockU f a)*swap f 1+swap f (blockV f b)*swap f 1) +
    ((Complex.I*(Real.sin (k/2):ℂ)^2)*Complex.I_sq) •
      (swap f (blockU f a)*(swap f (blockV f b)*swap f 1))

lemma tickQuotient_joint_analytic (f : Flux) {a b k : E → ℝ} {x : E}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hk : AnalyticAt ℝ k x)
    (hk0 : k x=0) : AnalyticAt ℝ (fun y => tickQuotient f (a y) (b y) (k y)) x := by
  have hh : AnalyticAt ℝ (fun y => k y/2) x := hk.div_const
  have hc := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp hh)
  have hs := (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp hh)
  have hη : AnalyticAt ℝ (fun y => (sineQuotient (k y/2):ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (sineQuotient_analytic.comp_of_eq hh (by simp [hk0]))
  have hU := swap_analytic f (blockU_analytic f ha)
  have hV := swap_analytic f (blockV_analytic f hb)
  have hS : AnalyticAt ℝ (fun _ : E => swap f 1) x := analyticAt_const
  have hI : AnalyticAt ℝ (fun _ : E => Complex.I) x := analyticAt_const
  exact (((hc.mul hη).div_const).smul (matrix_mul_analytic (hU.add hV) hS)).add
    ((((hI.mul hs).mul hη).div_const).smul
      (matrix_mul_analytic (analyticAt_const.add (matrix_mul_analytic hU hV)) hS))

end HarperSquare.StopProofs
