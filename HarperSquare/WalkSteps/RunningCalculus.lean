import HarperSquare.StopProofs.TransferCalculus
import HarperSquare.StopProofs.RunningAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! §3.2: ordinary analytic calculus on the running locus.
The entries of the period trace are rational in u,z. Their finite product
is jointly analytic away from u*z=0, and so is its phase derivative.
This supplies the local implicit charts without a resolved stopped gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter
namespace HarperSquare.WalkSteps

lemma D_joint_analytic (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => D f p.1 p.2) (u,z) := by
  have hr : ∀ j i l, AnalyticAt ℂ
      (fun p : ℂ × ℂ => Frow f p.1 p.2 (-1) j i l) (u,z) := by
    have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (u,z) := analyticAt_fst
    have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (u,z) := analyticAt_snd
    intro j i l
    fin_cases i <;> fin_cases l <;> dsimp [Frow,rowOver]
    · convert! (hf.add (hf.inv hu)).mul (hg.inv hz) using 1 <;>
        funext p <;> simp [div_eq_mul_inv]
    · convert! hf.sub ((analyticAt_const (v := omega f^j*(-1))).mul (hf.inv hu)) using 1 <;>
        funext p <;> simp [div_eq_mul_inv]
    · convert! hf.sub ((analyticAt_const (v := (omega f^j*(-1))⁻¹)).mul (hf.inv hu)) using 1 <;>
        funext p <;> simp [div_eq_mul_inv]
    · exact (hf.add (hf.inv hu)).mul hg
  have ho : ∀ n i l, AnalyticAt ℂ
      (fun p : ℂ × ℂ => ordered (Frow f p.1 p.2 (-1)) n i l) (u,z) := by
    intro n
    induction n with
    | zero => intro i l; exact analyticAt_const
    | succ n ih =>
      intro i l
      simp only [ordered,Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hr n i 0).mul (ih 0 l)).add ((hr n i 1).mul (ih 1 l))
  unfold D transfer Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  exact (ho f.q 0 0).add (ho f.q 1 1)

lemma Dtheta_joint_analytic (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => Dtheta f p.1 p.2) (u,z) := by
  let A : ℂ × ℂ → ℂ := fun p => D f p.1 p.2
  have ha : AnalyticAt ℂ A (u,z) := D_joint_analytic f u z hu hz
  have hp := ((ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)).analyticAt _).comp ha.fderiv
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.I*p.2*fderiv ℂ A p (0,1)) (u,z) :=
    (analyticAt_const.mul analyticAt_snd).mul hp
  apply h.congr
  filter_upwards [ha.eventually_analyticAt] with p hpa
  have hd := hpa.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have he : deriv (D f p.1) p.2=fderiv ℂ A p (0,1) := by
    simpa only [A,Function.comp_def,id_eq] using hd.deriv
  simp only [Dtheta,he]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma D_pullback_analytic (f : Flux) {u z : E → ℂ} {x : E}
    (hu : AnalyticAt ℝ u x) (hz : AnalyticAt ℝ z x) (hu0 : u x≠0) (hz0 : z x≠0) :
    AnalyticAt ℝ (fun y => D f (u y) (z y)) x := by
  have hA : AnalyticAt ℝ (fun p : ℂ × ℂ => D f p.1 p.2) (u x,z x) :=
    (D_joint_analytic f (u x) (z x) hu0 hz0).restrictScalars (𝕜 := ℝ)
  have hB : AnalyticAt ℝ (fun y : E => (u y,z y)) x := hu.prod hz
  exact AnalyticAt.comp (f := fun y : E => (u y,z y))
    (g := fun p : ℂ × ℂ => D f p.1 p.2) hA hB

lemma Dtheta_pullback_analytic (f : Flux) {u z : E → ℂ} {x : E}
    (hu : AnalyticAt ℝ u x) (hz : AnalyticAt ℝ z x) (hu0 : u x≠0) (hz0 : z x≠0) :
    AnalyticAt ℝ (fun y => Dtheta f (u y) (z y)) x := by
  have hA : AnalyticAt ℝ (fun p : ℂ × ℂ => Dtheta f p.1 p.2) (u x,z x) :=
    (Dtheta_joint_analytic f (u x) (z x) hu0 hz0).restrictScalars (𝕜 := ℝ)
  have hB : AnalyticAt ℝ (fun y : E => (u y,z y)) x := hu.prod hz
  exact AnalyticAt.comp (f := fun y : E => (u y,z y))
    (g := fun p : ℂ × ℂ => Dtheta f p.1 p.2) hA hB

lemma elapsed_pullback_analytic (f : Flux) {k : E → ℝ} {z : E → ℂ} {x : E}
    (hk : AnalyticAt ℝ k x) (hz : AnalyticAt ℝ z x) (hs : Real.sin (k x)≠0)
    (hu : (rapidity (k x):ℂ)≠0) (hz0 : z x≠0)
    (hD : Dtheta f (rapidity (k x)) (z x)≠0) :
    AnalyticAt ℝ (fun y => elapsedSlope f (k y) (z y)) x := by
  have hur := (StopProofs.rapidity_analytic (k x) hs).comp hk
  have huc := (Complex.ofRealCLM.analyticAt _).comp hur
  have hgrad := Dtheta_pullback_analytic f huc hz hu hz0
  have hRe := (Complex.reCLM.analyticAt _).comp (hgrad.inv hD)
  have hsin := Real.analyticAt_sin.comp hk
  have hcoef : AnalyticAt ℝ (fun _ : E => -(4*f.q:ℝ)) x := analyticAt_const
  convert! (hcoef.div hsin hs).mul hRe using 1
  funext y
  simp [elapsedSlope,phaseSlope,one_div]

end HarperSquare.WalkSteps
