import HarperSquare.Supplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.MainSteps

/-- §3, profile proof Step 2: the inverse-square-root integral is π.
Use the arcsine primitive, including its continuous endpoint values. -/
lemma inverse_sqrt_integral :
    IntegrableOn (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) closedBand ∧
      (∫ x in closedBand, (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) x) = Real.pi := by
  have hd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt Real.arcsin ((fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) x) x := by
    intro x hx
    simpa only [one_div] using Real.hasDerivAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg
    Real.continuous_arcsin.continuousOn hd
    (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hi' : IntervalIntegrable (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact hi
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) Real.continuous_arcsin.continuousOn hd hi'
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hi'
  · rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] at hv
    calc
      _ = Real.arcsin 1-Real.arcsin (-1) := hv
      _ = Real.pi := by rw [Real.arcsin_one,Real.arcsin_neg_one]; ring

end HarperSquare.MainSteps
