import HarperSquare.ProveWalk.HamiltonianTime
import HarperSquare.ProveWalk.ComplexODEUniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Proposition 7.3, Steps 2--3: the actual Harper
Hamiltonian field is holomorphic on the affine torus. Its solution
germs there satisfy the local uniqueness used for reflection and periods. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Matrix
namespace HarperSquare.ProveWalk

lemma row_joint_analytic (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (j : ℕ) (i l : Fin 2) : AnalyticAt ℂ (fun s : TimePair => Frow f s.1 s.2 (-1) j i l) p := by
  fin_cases i <;> fin_cases l <;>
    simp only [Frow,rowOver,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const]
  · exact (analyticAt_fst.add (analyticAt_fst.inv hp.1)).div analyticAt_snd hp.2
  · exact analyticAt_fst.sub (analyticAt_const.div analyticAt_fst hp.1)
  · exact analyticAt_fst.sub (analyticAt_const.div analyticAt_fst hp.1)
  · exact (analyticAt_fst.add (analyticAt_fst.inv hp.1)).mul analyticAt_snd

lemma ordered_pair_analytic (A : TimePair → ℕ → Mat₂ ℂ) (p : TimePair)
    (hA : ∀ n i j, AnalyticAt ℂ (fun s => A s n i j) p) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun s => ordered (A s) n i j) p := by
  induction n generalizing i j with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [ordered,Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hA n i 0).mul (ih 0 j)).add ((hA n i 1).mul (ih 1 j))

lemma D_joint_analytic (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    AnalyticAt ℂ (fun s : TimePair => D f s.1 s.2) p := by
  unfold D transfer
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  exact (ordered_pair_analytic (fun s => Frow f s.1 s.2 (-1)) p (row_joint_analytic f p hp) f.q 0 0).add
    (ordered_pair_analytic (fun s => Frow f s.1 s.2 (-1)) p (row_joint_analytic f p hp) f.q 1 1)

lemma flowVelocity_analytic (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    AnalyticAt ℂ (Preprint.flowVelocity f) p := by
  let H : TimePair → ℂ := fun s => D f s.1 s.2
  have hD := (D_joint_analytic f p hp).fderiv
  have h₁ : AnalyticAt ℂ (fun s => fderiv ℂ H s ((1,0):TimePair)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0):TimePair)).analyticAt _).comp hD
  have h₂ : AnalyticAt ℂ (fun s => fderiv ℂ H s ((0,1):TimePair)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1):TimePair)).analyticAt _).comp hD
  have hK (c : ℂ) : AnalyticAt ℂ (fun s : TimePair => c*s.1*s.2) p :=
    (analyticAt_const.mul analyticAt_fst).mul analyticAt_snd
  have hV : AnalyticAt ℂ (fun s : TimePair => hamiltonianVelocity (f.q:ℂ) s (levelDifferential f s)) p := by
    simpa only [hamiltonianVelocity,levelDifferential,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul]
      using! ((hK (Complex.I/(f.q:ℂ))).mul (analyticAt_const.mul h₂)).prod
        ((hK (-Complex.I/(f.q:ℂ))).mul (analyticAt_const.mul h₁))
  apply hV.congr
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2] with s hs₁ hs₂
  exact hamiltonianVelocity_eq_flow f s ⟨hs₁,hs₂⟩

lemma level_solution_germ_unique (f : Flux) (F G : ℂ → TimePair)
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFd : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt F (Preprint.flowVelocity f (F t)) t)
    (hGd : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt G (Preprint.flowVelocity f (G t)) t)
    (hinit : F 0 = G 0) (hp : (F 0).1 ≠ 0 ∧ (F 0).2 ≠ 0) :
    F =ᶠ[𝓝 (0:ℂ)] G :=
  analytic_pair_ode_unique (Preprint.flowVelocity f) F G (flowVelocity_analytic f (F 0) hp)
    hF hG hFd hGd hinit

end HarperSquare.ProveWalk
