import HarperSquare.KernelIntegral
import HarperSquare.ExampleProofs.Quadrants

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ExampleProofs

theorem trig_form_positive (c d t : ℝ) (hc : 0 < c) (hd : 0 < d) :
    0 < c*Real.cos t^2+d*Real.sin t^2 := by
  by_cases hcos : Real.cos t=0
  · have hsin : Real.sin t^2=1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    simp [hcos,hsin,hd]
  · exact add_pos_of_pos_of_nonneg (mul_pos hc (sq_pos_of_ne_zero hcos))
      (mul_nonneg hd.le (sq_nonneg _))

theorem cosine_kernel_full (lam : ℝ) (hl : |lam| < 1) :
    (∫ t in (0:ℝ)..2*Real.pi, (1-lam*Real.cos t)⁻¹) =
      2*Real.pi/Real.sqrt (1-lam^2) := by
  let h : ℝ → ℝ := fun t => (1-lam*Real.cos t)⁻¹
  have hc : Continuous h := (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀
    (fun t => (kernel_denominator_pos lam (Real.cos t) hl (Real.abs_cos_le_one t)).ne')
  have hr (t : ℝ) : h (2*Real.pi-t)=h t := by simp [h,Real.cos_two_pi_sub]
  have hs := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := Real.pi) h (2*Real.pi)
  simp only [hr,sub_zero] at hs
  rw [show 2*Real.pi-Real.pi=Real.pi by ring] at hs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2*Real.pi)), ← hs]
  rw [cosine_kernel_integral lam hl]
  ring

theorem cosine_kernel_double (lam : ℝ) (hl : |lam| < 1) :
    (∫ t in (0:ℝ)..2*Real.pi, (1-lam*Real.cos (2*t))⁻¹) =
      2*Real.pi/Real.sqrt (1-lam^2) := by
  let h : ℝ → ℝ := fun t => (1-lam*Real.cos t)⁻¹
  have hc : Continuous h := (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀
    (fun t => (kernel_denominator_pos lam (Real.cos t) hl (Real.abs_cos_le_one t)).ne')
  have hp : Function.Periodic h (2*Real.pi) := by intro t; simp [h,Real.cos_add_two_pi]
  have hz := hp.intervalIntegral_add_zsmul_eq 2 0 (fun a b => hc.intervalIntegrable a b)
  norm_num at hz
  rw [show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring] at hz
  have hs := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 2*Real.pi)
    h (by norm_num : (2:ℝ) ≠ 0)
  norm_num only [mul_zero,smul_eq_mul] at hs
  rw [show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring, hz] at hs
  change (∫ t in (0:ℝ)..2*Real.pi, h (2*t)) = _
  rw [hs]
  change (1/2:ℝ)*(2*(∫ t in (0:ℝ)..2*Real.pi, (1-lam*Real.cos t)⁻¹)) = _
  rw [cosine_kernel_full lam hl]
  ring

/-- The elementary quadrant integral used for the reciprocal height and the Poisson gain. -/
theorem reciprocal_quadratic_full (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (∫ t in (0:ℝ)..2*Real.pi, (c*Real.cos t^2+d*Real.sin t^2)⁻¹) =
      2*Real.pi/Real.sqrt (c*d) := by
  have hp : 0 < c+d := by linarith
  let lam := (d-c)/(c+d)
  have hl : |lam| < 1 := by
    apply abs_lt.mpr
    dsimp [lam]
    constructor
    · apply (lt_div_iff₀ hp).mpr
      linarith
    · apply (div_lt_iff₀ hp).mpr
      linarith
  have he (t : ℝ) : (c*Real.cos t^2+d*Real.sin t^2)⁻¹ =
      (2/(c+d))*(1-lam*Real.cos (2*t))⁻¹ := by
    have heq : c*Real.cos t^2+d*Real.sin t^2 =
        ((c+d)/2)*(1-lam*Real.cos (2*t)) := by
      dsimp [lam]
      rw [Real.cos_two_mul]
      field_simp [hp.ne']
      nlinarith [congrArg (fun s : ℝ => d*s) (Real.sin_sq_add_cos_sq t)]
    rw [heq,mul_inv_rev]
    simp only [inv_div,inv_inv]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,cosine_kernel_double lam hl]
  have hcd : 0 < Real.sqrt (c*d) := Real.sqrt_pos.mpr (mul_pos hc hd)
  have hs : Real.sqrt (1-lam^2) = 2*Real.sqrt (c*d)/(c+d) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by have h := (sq_lt_one_iff_abs_lt_one lam).mpr hl; linarith)]
    dsimp [lam]
    field_simp [hp.ne']
    nlinarith [Real.sq_sqrt (mul_pos hc hd).le,Real.sq_sqrt (mul_pos hd hc).le]
  rw [hs]
  field_simp [hp.ne',hcd.ne']
  <;> ring

end HarperSquare.ExampleProofs
