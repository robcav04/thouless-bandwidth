import HarperSquare.StopProofs.RunningAnalytic
import HarperSquare.StopProofs.StopLimit
import HarperSquare.StopProofs.JointTick

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
open Filter
namespace HarperSquare.StopProofs

structure LocalClockChart (f : Flux) (k t : ℝ) (z₀ : ℂ) (v₀ : ℝ) where
  z : ℝ × ℝ → ℂ
  speed : ℝ × ℝ → ℝ
  analytic_z : AnalyticAt ℝ z (k,t)
  analytic_speed : AnalyticAt ℝ speed (k,t)
  initial_z : z (k,t)=z₀
  initial_speed : speed (k,t)=v₀
  root : ∀ᶠ kt in 𝓝 (k,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0
  running : ∀ᶠ kt in 𝓝 (k,t), Real.sin kt.1≠0 → speed kt=elapsedSlope f kt.1 (z kt)

structure CompleteClockCharts (f : Flux) (k t : ℝ) where
  index : Type
  finite : Fintype index
  initial_z : index → ℂ
  initial_speed : index → ℝ
  chart : ∀ i, LocalClockChart f k t (initial_z i) (initial_speed i)
  enumerate : ∀ᶠ u in 𝓝[≠] k, ∀ ζ : ℂ,
    ζ∈tickRoots f u t ↔ ∃ i, ζ=(chart i).z (u,t)

def stopSign (b : Bool) : ℂ := if b then Complex.I else -Complex.I
def stopSpeed (f : Flux) (e : ℝ) (s : ℂ) : ℝ :=
  -(4*f.q:ℝ)*((4*Complex.I*s*((((P f).derivative.eval e):ℝ):ℂ))⁻¹).re

lemma stopSign_cases (b : Bool) : stopSign b=Complex.I ∨ stopSign b= -Complex.I := by
  cases b <;> simp [stopSign]

lemma stopSpeed_I (f : Flux) (e : ℝ) (hd : (P f).derivative.eval e≠0) :
    stopSpeed f e Complex.I=(f.q:ℝ)/(P f).derivative.eval e := by
  let d : ℝ := (P f).derivative.eval e
  have hi : 4*Complex.I*Complex.I*(d:ℂ)=((-4*d:ℝ):ℂ) := by
    push_cast
    linear_combination 4*(d:ℂ)*Complex.I_sq
  change -(4*f.q:ℝ)*((4*Complex.I*Complex.I*(d:ℂ))⁻¹).re=(f.q:ℝ)/d
  rw [hi,← Complex.ofReal_inv,Complex.ofReal_re]
  field_simp [hd]
  <;> ring

lemma stopSpeed_negI (f : Flux) (e : ℝ) (hd : (P f).derivative.eval e≠0) :
    stopSpeed f e (-Complex.I)= -(f.q:ℝ)/(P f).derivative.eval e := by
  let d : ℝ := (P f).derivative.eval e
  have hi : 4*Complex.I*(-Complex.I)*(d:ℂ)=((4*d:ℝ):ℂ) := by
    push_cast
    linear_combination -4*(d:ℂ)*Complex.I_sq
  change -(4*f.q:ℝ)*((4*Complex.I*(-Complex.I)*(d:ℂ))⁻¹).re= -(f.q:ℝ)/d
  rw [hi,← Complex.ofReal_inv,Complex.ofReal_re]
  field_simp [hd]
  <;> ring

lemma stopSpeed_abs (f : Flux) (e : ℝ) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I)
    (hd : (P f).derivative.eval e≠0) : |stopSpeed f e s|=rootWeight f e := by
  have hq : (0:ℝ)<f.q := by exact_mod_cast f.q_pos
  rcases hs with rfl | rfl
  · rw [stopSpeed_I f e hd,abs_div,abs_of_pos hq]
    rfl
  · rw [stopSpeed_negI f e hd,abs_div,abs_neg,abs_of_pos hq]
    rfl

lemma stopSpeed_ne_zero (f : Flux) (e : ℝ) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I)
    (hd : (P f).derivative.eval e≠0) : stopSpeed f e s≠0 := by
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  rcases hs with rfl | rfl
  · rw [stopSpeed_I f e hd]
    exact div_ne_zero hq hd
  · rw [stopSpeed_negI f e hd]
    exact div_ne_zero (neg_ne_zero.mpr hq) hd

def factorZ (s : ℂ) (g : ℝ × ℝ → ℂ) (kt : ℝ × ℝ) : ℂ :=
  s+(kt.1:ℂ)*g kt/4

lemma factorZ_zero (s : ℂ) (g : ℝ × ℝ → ℂ) (t : ℝ) : factorZ s g (0,t)=s := by
  simp [factorZ]

lemma factorZ_analytic (s : ℂ) {g : ℝ × ℝ → ℂ} {t : ℝ}
    (hg : AnalyticAt ℝ g (0,t)) : AnalyticAt ℝ (factorZ s g) (0,t) :=
  analyticAt_const.add
    ((((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul hg).div_const)

lemma tiedTick_joint_analytic (f : Flux) (k t : ℝ) (ht : |t|<4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => tiedTick f kt.1 kt.2) (k,t) := by
  have ha : AnalyticAt ℝ (fun kt : ℝ × ℝ => Real.arccos (kt.2/4)) (k,t) :=
    (arccos_analytic (t/4) (by rw [abs_div]; norm_num; linarith)).comp_of_eq
      (show AnalyticAt ℝ (fun kt : ℝ × ℝ => kt.2/4) (k,t) from analyticAt_snd.div_const) rfl
  exact tick_joint_analytic f ha ha.div_const analyticAt_fst

lemma tiedTick_root_analytic (f : Flux) (k t : ℝ) (ht : |t|<4)
    {z : ℝ × ℝ → ℂ} (hz : AnalyticAt ℝ z (k,t)) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => (tiedTick f kt.1 kt.2).charpoly.eval (z kt)) (k,t) := by
  have hI : AnalyticAt ℝ (fun _ : ℝ × ℝ =>
      (1:Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)) (k,t) := analyticAt_const
  have h := matrix_det_analytic ((hz.smul hI).sub (tiedTick_joint_analytic f k t ht))
  convert! h using 1
  funext kt
  rw [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  rfl

lemma rapidity_pi_sub (k : ℝ) : rapidity (Real.pi-k)=(rapidity k)⁻¹ := by
  rw [rapidity,show (Real.pi-k)/2=Real.pi/2-k/2 by ring,
    Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,rapidity,inv_div]

end HarperSquare.StopProofs
