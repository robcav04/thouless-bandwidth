import HarperSquare.Interfaces
import HarperSquare.PreprintHilbert
import HarperSquare.ProveSiteRes.Transfer
import HarperSquare.ProveSiteRes.DensityMeasure
import HarperSquare.ProveSiteRes.MagneticMoments
import HarperSquare.ProveSiteRes.HilbertReadout
import HarperSquare.ProveSiteRes.HeightProperties
import HarperSquare.ProveSiteRes.HeightDistribution

/-! Concrete site laws and Green functions for Appendix A. The Harper law
is the uniform-wrap, normalized block spectral law, with multiplicities.
Its identification with the origin's spectral law is a separate statement. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-- Appendix A: the origin spectral probability, identified by compact
support and all moments of the actual lattice operator at the origin. -/
theorem harper_site_law_moments (f : Flux) :
    IsProbabilityMeasure (harperSiteLaw f) ∧
    harperSiteLaw f (Icc (-4:ℝ) 4)ᶜ = 0 ∧
    ∀ d : ℕ, (∫ E : ℝ, (E:ℂ)^d ∂harperSiteLaw f) =
      ((squareHarper f)^d) (fun s => if s = (0,0) then 1 else 0) (0,0) := by
  -- A.1 Steps 1 and 3: normalized Bloch moments, Fourier constant
  -- coefficients, and magnetic translation of the diagonal lattice returns.
  exact ⟨ProveSiteRes.magnetic_probability f,ProveSiteRes.magnetic_supported f,
    ProveSiteRes.magnetic_moments f⟩

/-- Corollary A.1(i): the free-square site probability and its density. -/
theorem square_site_law_density :
    squareSiteLaw = densityMeasure squareSiteDensity ∧
    IsProbabilityMeasure squareSiteLaw := by
  -- Appendix A.1 Steps 1–2: Fourier angles and the uniform two-to-one
  -- torus covering give the one-angle Green integral. Its dominated
  -- upper boundary splits into the two printed elliptic substitutions.
  -- Stieltjes inversion on compact regular intervals, reflection, and
  -- the three null exceptional points identify the full site measure.
  exact ⟨ProveSiteRes.free_density_measure,ProveSiteRes.free_probability⟩

/-- Appendix A: the two Cauchy transforms are exactly the Hilbert-space
origin resolvent elements appearing in Corollary A.1. -/
theorem site_hilbert_resolvents (f : Flux) (z : ℂ) (hz : 0 < z.im) :
    harperSiteGreen f z = inner ℂ Preprint.originVector
      ((Ring.inverse (z • (1 : Preprint.SquareOperator)-Preprint.hilbertH f))
        Preprint.originVector) ∧
    squareSiteGreen z = inner ℂ Preprint.originVector
      ((Ring.inverse (z • (1 : Preprint.SquareOperator)-
        Polynomial.aeval (Preprint.hilbertH f) (P f))) Preprint.originVector) := by
  -- A.1 Step 1: the origin spectral theorem, using compact moment
  -- identification and the actual Hilbert continuous functional calculus.
  -- Chambers' qℤ² restriction supplies the second spectral law.
  exact ProveSiteRes.hilbert_readouts f z hz

/-- Corollary A.2: q-step transfer definition and level-only height. -/
theorem lyapunov_level_identity (f : Flux) (E : ℝ) :
    (f.q:ℝ)*eastLyapunov f E = lyapunovHeight ((P f).eval E) := by
  -- Appendix A.2, Step 1: the determinant-one period transfer has trace
  -- P(E)-2cos(qφ). Its reciprocal roots give the growing-root logarithm;
  -- the q-fold uniform phase covering gives the level-only average.
  exact ProveSiteRes.averaged_transfer_growth f E

/-- Corollary A.2: evenness, centre, derivative, integral and edge height. -/
theorem lyapunov_height_properties :
    Continuous lyapunovHeight ∧
    (∀ t, lyapunovHeight (-t) = lyapunovHeight t) ∧ lyapunovHeight 0 = 0 ∧
    (∀ t : ℝ, 0 < t → t < 4 → HasDerivAt lyapunovHeight (M (t/4)/4) t) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 4 → lyapunovHeight t = ∫ s in (0:ℝ)..t, M (s/4)/4) ∧
    lyapunovHeight 4 = 4*catalan/Real.pi := by
  -- A.2 Steps 1–2: continuity/evenness of the growing-root average;
  -- the nonnegative threshold primitive and Tonelli; the east-angle
  -- tangent-half-angle residue with the product of principal roots;
  -- dominated boundary convergence at the simple cosine crossings;
  -- (A.1), then FTC and the Section 3 Catalan integral at the edge.
  exact ⟨ProveSiteRes.height_continuous,ProveSiteRes.height_even,
    ProveSiteRes.height_zero,ProveSiteRes.height_hasDerivAt,
    ProveSiteRes.height_integral,ProveSiteRes.height_edge⟩

/-- Corollary A.2: every interval, with its original endpoint convention;
uniform in reduced p and, as the proof states, in the interval J. -/
theorem lyapunov_height_distribution :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ J : Set ℝ, Set.OrdConnected J → J ⊆ Icc 0 (4*catalan/Real.pi) →
      |(f.q:ℝ)*(volume {E : ℝ | E ∈ fullSpectrum f ∧
          (f.q:ℝ)*eastLyapunov f E ∈ J}).toReal - 8*(volume J).toReal| < ε := by
  -- A.2 Step 3: strict positive-half height gives an inverse-height
  -- interval; reflection gives the second interval. Endpoints are null,
  -- and the error of their union is bounded by the uniform whole-band
  -- L¹ error, independently of J and the reduced numerator.
  exact ProveSiteRes.height_distribution

end HarperSquare

