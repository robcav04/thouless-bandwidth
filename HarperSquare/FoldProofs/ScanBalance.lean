import HarperSquare.FoldProofs.ScanParameters
import HarperSquare.FoldProofs.InteriorHarmonics
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import HarperSquare.FoldProofs.ScanGeometry
import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import HarperSquare.EnergyHyperbolic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import HarperSquare.FoldProofs.EdgeExterior
import HarperSquare.FoldProofs.ScanCore
import HarperSquare.FoldProofs.ScanCoarea
import HarperSquare.FoldProofs.ExteriorFinite

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem phaseScan_test (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0)
    (Φ : ℝ → ℝ) (hΦ : Measurable Φ) :
    (∫ s, Φ s*phaseDensity f k s)=
      (f.q/(2*|Real.sin k|))*(∫ θ in (0:ℝ)..2*Real.pi, Φ (scanLevel f k θ)) := by
  have hm := (phaseDensity_measurable f k hk).ennreal_ofReal
  have hh := integral_withDensity_eq_integral_toReal_smul (μ := volume) hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) Φ
  have he : (∫ s, Φ s*phaseDensity f k s)=∫ s, Φ s ∂densityMeasure (phaseDensity f k) := by
    simpa only [densityMeasure,ENNReal.toReal_ofReal (phaseDensity_nonnegative f k _),smul_eq_mul,mul_comm] using hh.symm
  rw [he,← phaseScan_coarea f k hk,phaseScan,integral_smul_measure,
    integral_map (show Measurable (scanLevel f k) from
      (continuous_iff_continuousAt.mpr fun t => (scanLevel_analytic f k t).continuousAt).measurable).aemeasurable
      hΦ.aestronglyMeasurable,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]

end HarperSquare.FoldProofs
