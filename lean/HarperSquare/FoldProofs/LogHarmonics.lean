import HarperSquare.FoldProofs.Elementary
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem phase_norm (γ : ℝ) : ‖phase γ‖ = 1 := by simp [phase, Complex.norm_exp]

end HarperSquare.FoldProofs
