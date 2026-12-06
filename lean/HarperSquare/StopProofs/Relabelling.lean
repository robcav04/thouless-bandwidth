import HarperSquare.Core
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
open scoped Topology
open MeasureTheory Filter Set intervalIntegral
namespace HarperSquare.StopProofs

lemma phase_norm (k : ℝ) : ‖phase k‖=1 := by simp [phase, Complex.norm_exp]

end HarperSquare.StopProofs
