import HarperSquare.ProveWalk.SquareRecover
import HarperSquare.ProveWalk.SquareMeromorphicFlow

/-! Lemma 6.4(ii): recover the actual one-site elapsed-time
trajectory from a finite quartic time chart. The level equation and
first velocity determine the second velocity on the regular locus. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma recoveredSquareZ_analytic (x : ℝ) (p : TimePair) (hd : 1+p.1^2 ≠ 0) :
    AnalyticAt ℂ (recoveredSquareZ x) p :=
  ((analyticAt_const.mul analyticAt_fst).sub (analyticAt_const.mul analyticAt_snd)).div
    (analyticAt_const.add (analyticAt_fst.pow 2)) hd

lemma recovered_curve_velocity (x : ℝ) (q : ℂ → Preprint.SquarePatch x) (t : ℂ)
    (ha : AnalyticAt ℂ (fun s => (q s).val) t)
    (hv : HasDerivAt (fun s => (q s).val) (Preprint.squareVelocity x true (q t).val) t)
    (hu : (q t).val.1 ≠ 0) (hd : 1+(q t).val.1^2 ≠ 0) (hR : (q t).val.2 ≠ 0) :
    HasDerivAt (fun s => ((q s).val.1,recoveredSquareZ x (q s).val))
      (Preprint.flowVelocity freeFlux ((q t).val.1,recoveredSquareZ x (q t).val)) t := by
  let γ : ℂ → TimePair := fun s => ((q s).val.1,recoveredSquareZ x (q s).val)
  have hau : AnalyticAt ℂ (fun s => (q s).val.1) t := analyticAt_fst.comp ha
  have haz : AnalyticAt ℂ (fun s => recoveredSquareZ x (q s).val) t :=
    AnalyticAt.comp (f := fun s => (q s).val) (g := recoveredSquareZ x) (x := t)
      (recoveredSquareZ_analytic x (q t).val hd) ha
  have hγa : AnalyticAt ℂ γ t := hau.prod haz
  have hγ : HasDerivAt γ (deriv γ t) t := hγa.differentiableAt.hasDerivAt
  have hp : (γ t).1 ≠ 0 ∧ (γ t).2 ≠ 0 := ⟨hu,(recovered_square_z_data x (q t) hd).1⟩
  have hfirst : (deriv γ t).1 = (q t).val.2/2 := by
    have h₁ := (hasFDerivAt_fst (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t hγ
    have h₂ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (q t).val)).comp_hasDerivAt t hv
    exact h₁.unique h₂
  have hVfirst : (Preprint.flowVelocity freeFlux (γ t)).1 = (q t).val.2/2 :=
    recovered_square_first_velocity x (q t) hu hd
  have hα2 : levelDifferential freeFlux (γ t) (0,1) ≠ 0 := by
    intro hz
    have hzero : (Preprint.flowVelocity freeFlux (γ t)).1 = 0 := by
      rw [← hamiltonianVelocity_eq_flow freeFlux (γ t) hp]
      simp [hamiltonianVelocity,hz]
    exact (div_ne_zero hR (by norm_num : (2:ℂ) ≠ 0)) (hVfirst.symm.trans hzero)
  have hnearU : ∀ᶠ s in 𝓝 t, (q s).val.1 ≠ 0 := hau.continuousAt.eventually_ne hu
  have hnearD : ∀ᶠ s in 𝓝 t, 1+(q s).val.1^2 ≠ 0 :=
    (show ContinuousAt (fun s => 1+(q s).val.1^2) t from
      continuousAt_const.add (hau.continuousAt.pow 2)).eventually_ne hd
  have hlevel : (fun s => D freeFlux (γ s).1 (γ s).2) =ᶠ[𝓝 t] (fun _ => (4*x:ℂ)) := by
    filter_upwards [hnearU,hnearD] with s hsU hsD
    change D freeFlux (q s).val.1 (recoveredSquareZ x (q s).val) = (4*x:ℂ)
    have hs := recovered_square_level x (q s) hsU hsD
    rw [freeFlux_D]
    change hop (q s).val.1*hop (recoveredSquareZ x (q s).val) = (4*x:ℂ)
    change hop (q s).val.1*hop (recoveredSquareZ x (q s).val)/4 = (x:ℂ) at hs
    push_cast
    linear_combination 4*hs
  have hD := StopProofs.D_joint_differentiable freeFlux (γ t).1 (γ t).2 hp.1 hp.2
  have hc := hD.hasFDerivAt.comp_hasDerivAt t hγ
  have hzero := (hc.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const t (4*x:ℂ))
  have htan : levelDifferential freeFlux (γ t) (deriv γ t) = 0 := by
    change (1/4:ℂ)*fderiv ℂ (fun p : TimePair => D freeFlux p.1 p.2) (γ t) (deriv γ t) = 0
    rw [hzero,mul_zero]
  have he := tangent_vector_of_first (levelDifferential freeFlux (γ t)) (deriv γ t)
    (Preprint.flowVelocity freeFlux (γ t)) 1 htan (levelDifferential_flow_tangent freeFlux (γ t) hp)
    hα2 (by rw [one_mul,hfirst,hVfirst])
  rw [he,one_smul] at hγ
  exact hγ

end HarperSquare.ProveWalk

