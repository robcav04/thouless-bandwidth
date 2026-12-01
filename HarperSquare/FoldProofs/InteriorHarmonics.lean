import HarperSquare.FoldProofs.LogHarmonics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem phase_add (a b : ℝ) : phase (a+b) = phase a*phase b := by
  unfold phase
  push_cast
  rw [add_mul, Complex.exp_add]

theorem phase_two_pi : phase (2*Real.pi) = 1 := by
  apply Complex.ext <;> simp [phase, Complex.exp_mul_I]

theorem phase_periodic : Function.Periodic phase (2*Real.pi) := by
  intro γ
  rw [phase_add, phase_two_pi, mul_one]

end HarperSquare.FoldProofs
