import HarperSquare.Core
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace HarperSquare.EdgeSteps

def upperBoundaryPoint (lam : ℝ) : ℂ := phase (Real.arccos lam)
def lowerBoundaryPoint (lam : ℝ) : ℂ := phase (-Real.arccos lam)

/-- The symmetric lift in the boundary paragraph preceding Proposition
9.2: split mass equally between the conjugate points. -/
def symmetricBoundaryLift (μ : Measure ℝ) : Measure ℂ :=
  ENNReal.ofReal (1/2:ℝ) • μ.map upperBoundaryPoint +
    ENNReal.ofReal (1/2:ℝ) • μ.map lowerBoundaryPoint

lemma upperBoundaryPoint_measurable : Measurable upperBoundaryPoint := by
  unfold upperBoundaryPoint phase
  fun_prop

lemma lowerBoundaryPoint_measurable : Measurable lowerBoundaryPoint := by
  unfold lowerBoundaryPoint phase
  fun_prop

lemma boundary_points_project (lam : ℝ) (hlam : lam ∈ closedBand) :
    (upperBoundaryPoint lam).re = lam ∧ (lowerBoundaryPoint lam).re = lam := by
  simp [upperBoundaryPoint,lowerBoundaryPoint,phase,Complex.exp_re,
    Real.cos_arccos hlam.1 hlam.2]

lemma boundary_points_unit (lam : ℝ) :
    ‖upperBoundaryPoint lam‖ = 1 ∧ ‖lowerBoundaryPoint lam‖ = 1 := by
  simp [upperBoundaryPoint,lowerBoundaryPoint,phase,Complex.norm_exp]

lemma boundary_points_merge_at_tips :
    upperBoundaryPoint (-1) = -1 ∧ lowerBoundaryPoint (-1) = -1 ∧
      upperBoundaryPoint 1 = 1 ∧ lowerBoundaryPoint 1 = 1 := by
  simp [upperBoundaryPoint,lowerBoundaryPoint,phase,Complex.exp_neg,Complex.exp_pi_mul_I]

instance symmetricBoundaryLift_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmetricBoundaryLift μ) where
  measure_univ := by
    simp only [symmetricBoundaryLift,Measure.add_apply,Measure.smul_apply,
      measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num

end HarperSquare.EdgeSteps

