import HarperSquare.EllipticTools
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HarperSquare.ExampleProofs

/-- The four equal quadrants used in the half-flux time substitution. -/
theorem elliptic_quadrants (x : ℝ) (hx : |x| < 1) :
    (∫ s in (0:ℝ)..Real.pi, (delta x s)⁻¹) = 2*K x ∧
    (∫ s in (0:ℝ)..2*Real.pi, (delta x s)⁻¹) = 4*K x := by
  let h : ℝ → ℝ := fun s => (delta x s)⁻¹
  have hi (a b : ℝ) : IntervalIntegrable h volume a b :=
    (elliptic_integrand_continuous x hx).intervalIntegrable a b
  have hr (s : ℝ) : h (Real.pi-s) = h s := by
    simp [h, delta, Real.sin_pi_sub]
  have hp : Function.Periodic h Real.pi := by
    intro s
    simp [h, delta, Real.sin_add_pi]
  have hq : (∫ s in Real.pi/2..Real.pi, h s) = K x := by
    have hs := intervalIntegral.integral_comp_sub_left
      (a := (0:ℝ)) (b := Real.pi/2) h Real.pi
    simp only [hr, sub_zero] at hs
    rw [show Real.pi-Real.pi/2 = Real.pi/2 by ring] at hs
    exact hs.symm
  have hh : (∫ s in (0:ℝ)..Real.pi, h s) = 2*K x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi 0 (Real.pi/2)) (hi (Real.pi/2) Real.pi), hq]
    change K x + K x = 2*K x
    ring
  refine ⟨hh, ?_⟩
  have htwo := hp.intervalIntegral_add_zsmul_eq 2 0 hi
  norm_num at htwo
  simpa [h, hh, show (2:ℝ)* (2*K x) = 4*K x by ring] using htwo

theorem delta_positive (x : ℝ) (hx : |x| < 1) (s : ℝ) : 0 < delta x s := by
  apply Real.sqrt_pos.mpr
  have hs : Real.sin s^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.cos s)]
  have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr hx
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

/-- The real angle is the global inverse of its strictly increasing elapsed time. -/
theorem inverse_elliptic_time (x : ℝ) (hx : |x| < 1) :
    let T : ℝ → ℝ := fun ψ => ∫ s in (0:ℝ)..ψ, (delta x s)⁻¹
    (∀ v, T (Function.invFun T v) = v) ∧
    (∀ v, HasDerivAt (Function.invFun T) (delta x (Function.invFun T v)) v) := by
  let h : ℝ → ℝ := fun s => (delta x s)⁻¹
  let T : ℝ → ℝ := fun ψ => ∫ s in (0:ℝ)..ψ, h s
  have hc : Continuous h := elliptic_integrand_continuous x hx
  have hi (a b : ℝ) : IntervalIntegrable h volume a b := hc.intervalIntegrable a b
  have hp : ∀ s, 0 < h s := fun s => inv_pos.mpr (delta_positive x hx s)
  have hd (s : ℝ) : HasDerivAt T (h s) s :=
    intervalIntegral.integral_hasDerivAt_right (hi 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hT : Continuous T := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hperiod : Function.Periodic h Real.pi := by
    intro s
    simp [h, delta, Real.sin_add_pi]
  have hsurj : Function.Surjective T := hT.surjective
    (hperiod.tendsto_atTop_intervalIntegral_of_pos' (hi 0 Real.pi) hp Real.pi_pos)
    (hperiod.tendsto_atBot_intervalIntegral_of_pos' (hi 0 Real.pi) hp Real.pi_pos)
  have hm : StrictMono T := strictMono_of_hasDerivAt_pos hd hp
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective T hsurj
  have he : (e : ℝ → ℝ) = T := rfl
  have hright (v : ℝ) : T (Function.invFun T v) = v :=
    Function.rightInverse_invFun hsurj v
  have heq : Function.invFun T = (e.symm : ℝ → ℝ) := by
    funext v
    apply hm.injective
    rw [hright]
    change v = e (e.symm v)
    exact (e.apply_symm_apply v).symm
  have hInv : Continuous (Function.invFun T) := by
    rw [heq]
    exact e.symm.continuous
  refine ⟨hright, ?_⟩
  intro v
  have hh := HasDerivAt.of_local_left_inverse hInv.continuousAt
    (hd (Function.invFun T v)) (ne_of_gt (hp _)) (Filter.Eventually.of_forall hright)
  simpa only [h, inv_inv] using hh

end HarperSquare.ExampleProofs
