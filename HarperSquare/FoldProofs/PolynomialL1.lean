import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import HarperSquare.FoldProofs.LogHarmonics
import HarperSquare.FoldProofs.KernelHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem integrable_continuous_mul_supported (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ closedBand)
    (f : ℝ → ℝ) (hf : Integrable f μ) (c : ℝ → ℝ) (hc : Continuous c) :
    Integrable (fun x => c x*f x) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn : ContinuousOn (fun x => ‖c x‖) closedBand)
  exact hf.bdd_mul hc.aestronglyMeasurable (hμ.mono fun x hx => hC ⟨x,hx,rfl⟩)

end HarperSquare.FoldProofs
