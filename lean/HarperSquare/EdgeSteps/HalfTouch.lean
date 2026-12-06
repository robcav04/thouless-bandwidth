import HarperSquare.Examples

noncomputable section
open Polynomial
namespace HarperSquare.EdgeSteps

/-- Example 9.3: specialise q/(4 sqrt(|s''(0)|)) at the half-flux
quadratic P(E)=E²-4, so s''(0)=1/2. -/
lemma half_touch_value :
    (halfFlux.q:ℝ)/(4*Real.sqrt (|(P halfFlux).derivative.derivative.eval 0/4|)) =
      (Real.sqrt 2)⁻¹ := by
  rw [prop5a_polynomial]
  norm_num [halfFlux]
  have hs : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp [hs.ne']
  <;> nlinarith [hsq]

end HarperSquare.EdgeSteps
