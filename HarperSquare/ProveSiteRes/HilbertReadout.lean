import HarperSquare.ProveSiteRes.Operator
import HarperSquare.ProveSiteRes.SpectralReadout
import HarperSquare.ProveSiteRes.MagneticMoments
import HarperSquare.ProveSiteRes.WholePeriodReturns
import HarperSquare.ProveSiteRes.DensityMeasure

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

theorem magnetic_hilbert_moments (f : Flux) (d : ℕ) :
    (∫ s : ℝ, (s:ℂ)^d ∂magneticLaw f) = inner ℂ Preprint.originVector
      (((Preprint.hilbertH f)^d) Preprint.originVector) := by
  rw [magnetic_moments,origin_coefficient]
  have h := congrFun (hilbert_power_coordinates f d Preprint.originVector) (0,0)
  rw [origin_coordinates] at h
  exact h.symm

theorem free_hilbert_moments (f : Flux) (d : ℕ) :
    (∫ s : ℝ, (s:ℂ)^d ∂freeLaw) = inner ℂ Preprint.originVector
      (((Polynomial.aeval (Preprint.hilbertH f) (P f))^d) Preprint.originVector) := by
  rw [free_moments,origin_coefficient]
  have h := congrFun (whole_period_coordinates f d Preprint.originVector) (0,0)
  rw [origin_coordinates] at h
  exact (whole_period_returns f d).symm.trans h.symm

/-- A.1 Step 1: the spectral theorem at the actual Hilbert-space origin,
with Chambers' qℤ² restriction supplying the second spectral law. -/
theorem hilbert_readouts (f : Flux) (z : ℂ) (hz : 0 < z.im) :
    magneticGreen f z = inner ℂ Preprint.originVector
      ((Ring.inverse (z • (1 : Preprint.SquareOperator)-Preprint.hilbertH f)) Preprint.originVector) ∧
    freeGreen z = inner ℂ Preprint.originVector
      ((Ring.inverse (z • (1 : Preprint.SquareOperator)-
        Polynomial.aeval (Preprint.hilbertH f) (P f))) Preprint.originVector) := by
  haveI := magnetic_probability f
  haveI := free_probability
  constructor
  · exact moment_resolvent_readout (magneticLaw f) (magnetic_supported f)
      (Preprint.hilbertH f) Preprint.originVector (hilbertH_selfAdjoint f) (hilbertH_norm f)
      (magnetic_hilbert_moments f) z hz
  · have hself := polynomial_selfAdjoint (Preprint.hilbertH f) (hilbertH_selfAdjoint f) (P f)
    exact moment_resolvent_readout freeLaw free_supported
      (Polynomial.aeval (Preprint.hilbertH f) (P f)) Preprint.originVector hself (whole_period_norm f)
      (free_hilbert_moments f) z hz

end HarperSquare.ProveSiteRes
