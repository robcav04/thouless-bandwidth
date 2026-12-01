import HarperSquare.ProveSiteRes.HilbertReadout
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

/-- A.1 Step 1: the spectral theorem sends the origin's Harper law
under P to the law of P(H). Chambers' whole-period hops identify this
with the free-square origin law on qℤ². Bounded continuous tests suffice
to identify the two finite Borel measures. -/
theorem spectral_pushforward (f : Flux) :
    Measure.map (P f).eval (magneticLaw f) = freeLaw := by
  haveI := magnetic_probability f
  haveI := free_probability
  haveI : IsProbabilityMeasure (Measure.map (P f).eval (magneticLaw f)) := by infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro Φ
  rw [integral_map (P f).continuous.measurable.aemeasurable Φ.continuous.aestronglyMeasurable]
  exact polynomial_test_transfer (magneticLaw f) freeLaw
    (magnetic_supported f) free_supported (Preprint.hilbertH f) Preprint.originVector
    (hilbertH_selfAdjoint f) (hilbertH_norm f) (magnetic_hilbert_moments f)
    (P f) (whole_period_norm f) (free_hilbert_moments f) Φ Φ.continuous
end HarperSquare.ProveSiteRes


