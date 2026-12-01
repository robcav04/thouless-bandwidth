import HarperSquare.FoldProofs.Elementary
import HarperSquare.EdgeSteps.QuadraticLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem elliptic_small_bound (x : ℝ) (hx : |x| ≤ 1/2) : M x ≤ 2 := by
  have hi := (elliptic_integrand_continuous x (by linarith : |x| < 1)).intervalIntegrable
    (μ := volume) 0 (Real.pi/2)
  have hb : ∀ ψ : ℝ, (delta x ψ)⁻¹ ≤ 2 := by
    intro ψ
    have hx2 : x^2 ≤ 1/4 := by nlinarith [sq_abs x, abs_nonneg x]
    have hs2 : Real.sin ψ^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have hmul := mul_le_mul_of_nonneg_left hs2 (sq_nonneg x)
    have hs : 0 ≤ 1-x^2*Real.sin ψ^2 := by linarith
    have hr := Real.sq_sqrt hs
    have hd : 1/2 ≤ delta x ψ := by
      dsimp [delta]
      nlinarith [Real.sqrt_nonneg (1-x^2*Real.sin ψ^2)]
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < delta x ψ)).mpr
    linarith
  have hi2 := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi
    (intervalIntegrable_const (c := (2:ℝ))) (fun ψ _ => hb ψ)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi2
  unfold M K
  have hp := mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ 2/Real.pi)
  calc
    _ ≤ (2/Real.pi)*(Real.pi/2*2) := hp
    _ = 2 := by field_simp

/-- Proposition 9.1, Step 4: quadratic edge majorant and the split at
sqrt(1-|x|), as in equation (9.4). -/
theorem elliptic_large_bound (x : ℝ) (hx : |x| < 1) (hl : 1/2 ≤ |x|) :
    M x ≤ 16*(Real.log (1+Real.pi/2)+|Real.log (1-|x|)|) :=
  EdgeSteps.elliptic_large_bound x hx hl

theorem logarithmic_bound : ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ band, |M x| ≤ C*(1+|Real.log (1-|x|)|) := by
  let A := Real.log (1+Real.pi/2)
  have hA : 0 ≤ A := Real.log_nonneg (by linarith [Real.pi_pos])
  refine ⟨16*(1+A)+2, by positivity, ?_⟩
  intro x hx
  rw [abs_of_pos (reference_positive x hx)]
  by_cases hl : |x| ≤ 1/2
  · have hb := elliptic_small_bound x hl
    nlinarith [abs_nonneg (Real.log (1-|x|)), mul_nonneg hA (abs_nonneg (Real.log (1-|x|)))]
  · have hb := elliptic_large_bound x (abs_lt.mpr hx) (le_of_lt (lt_of_not_ge hl))
    change M x ≤ (16*(1+A)+2)*(1+|Real.log (1-|x|)|)
    change M x ≤ 16*(A+|Real.log (1-|x|)|) at hb
    nlinarith [abs_nonneg (Real.log (1-|x|)), mul_nonneg hA (abs_nonneg (Real.log (1-|x|)))]

end HarperSquare.FoldProofs
