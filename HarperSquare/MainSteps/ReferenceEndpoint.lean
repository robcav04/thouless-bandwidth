import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.MainSteps

/-- §3, profile proof Step 2: the weighted defining angular integrand
is bounded by 1 throughout the band. -/
lemma weighted_angular_bound (y ψ : ℝ) (hy : |y| < 1) :
    0 ≤ Real.sqrt (1-y^2)*(delta y ψ)⁻¹ ∧
      Real.sqrt (1-y^2)*(delta y ψ)⁻¹ ≤ 1 := by
  have hy2 : y^2 < 1 := (sq_lt_one_iff_abs_lt_one y).mpr hy
  have hs : Real.sin ψ^2 ≤ 1 := Real.sin_sq_le_one ψ
  have hden : 0 < delta y ψ := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg y)]
  constructor
  · positivity
  · rw [← div_eq_mul_inv, div_le_one hden]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg y)]

/-- §3, Step 2: integrating the angular bound 1 also bounds the
weighted reference profile directly, without a reference-fold representation. -/
lemma weighted_reference_bound (x : ℝ) (hx : |x| < 1) :
    |Real.sqrt (1-x^2)*M x| ≤ 1 := by
  let F : ℝ → ℝ := fun ψ => Real.sqrt (1-x^2)*(delta x ψ)⁻¹
  have hp (ψ : ℝ) : 0 < delta x ψ := by
    apply Real.sqrt_pos.mpr
    have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr hx
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one ψ) (sq_nonneg x)]
  have hc : Continuous (fun ψ => delta x ψ) := by dsimp [delta]; fun_prop
  have hi : IntervalIntegrable F volume 0 (Real.pi/2) :=
    (continuous_const.mul (hc.inv₀ (fun ψ => (hp ψ).ne'))).intervalIntegrable _ _
  have hzero : 0 ≤ ∫ ψ in (0:ℝ)..Real.pi/2, F ψ := by
    apply intervalIntegral.integral_nonneg Real.pi_div_two_pos.le
    intro ψ _
    exact (weighted_angular_bound x ψ hx).1
  have hle := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi
    (intervalIntegrable_const (c := (1:ℝ))) (fun ψ _ => (weighted_angular_bound x ψ hx).2)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hle
  have he : Real.sqrt (1-x^2)*M x = (2/Real.pi)*(∫ ψ in (0:ℝ)..Real.pi/2, F ψ) := by
    simp only [M,K,F,intervalIntegral.integral_const_mul]
    ring
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) hzero)]
  calc
    _ ≤ (2/Real.pi)*(Real.pi/2) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp

/-- §3, profile proof Step 2: dominated convergence in the defining
angular integral, excluding only the single endpoint ψ=π/2. -/
theorem reference_weighted_endpoint_dominated :
    Tendsto (fun y => Real.sqrt (1-y^2)*M y) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let μ := volume.restrict (Ioo (0:ℝ) (Real.pi/2))
  let F : ℝ → ℝ → ℝ := fun y ψ => Real.sqrt (1-y^2)*(delta y ψ)⁻¹
  have hy : ∀ᶠ y : ℝ in 𝓝[<] 1, |y| < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1:ℝ) < 1 by norm_num))] with y h₁ h₂
    exact abs_lt.mpr ⟨h₂,h₁⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := F) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall (fun y => by dsimp [F,delta]; fun_prop))
    (hy.mono (fun y hy => Eventually.of_forall (fun ψ => by
      have hb := weighted_angular_bound y ψ hy
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2))) (integrable_const 1) ?_
  · have he (y : ℝ) : Real.sqrt (1-y^2)*M y =
        (2/Real.pi)*(∫ ψ, F y ψ ∂μ) := by
      rw [M,K]
      dsimp [μ,F]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul]
      ring
    simp only [integral_zero] at h
    simpa only [he,mul_zero] using h.const_mul (2/Real.pi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
    have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hψ.1],hψ.2⟩
    have hd : delta 1 ψ ≠ 0 := by
      apply ne_of_gt
      apply Real.sqrt_pos.mpr
      nlinarith [Real.sin_sq_add_cos_sq ψ, sq_pos_of_pos hc]
    have hnum : Tendsto (fun y : ℝ => Real.sqrt (1-y^2)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => Real.sqrt (1-y^2)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    have hden : ContinuousAt (fun y => (delta y ψ)⁻¹) 1 := by
      have hc : ContinuousAt (fun y => delta y ψ) 1 := by dsimp [delta]; fun_prop
      exact hc.inv₀ hd
    simpa only [F,zero_mul] using hnum.mul (hden.tendsto.mono_left nhdsWithin_le_nhds)

end HarperSquare.MainSteps
