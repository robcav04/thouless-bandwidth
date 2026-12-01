import HarperSquare.ProveWalk.MomentumMeanProof
import HarperSquare.ProveWalk.PhaseTorusMoments
import HarperSquare.Layers
import HarperSquare.PreprintCircuit
import HarperSquare.FoldProofs.ScanBandAverage
import HarperSquare.FoldProofs.ScanAverageSetup
import HarperSquare.FoldProofs.ReciprocalTest
import Mathlib.MeasureTheory.Measure.GiryMonad
import HarperSquare.PoissonSteps.OddZero

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

def MeanMeasurement : Prop := ∀ f x, x ∈ band → B f 0 (4*x) = (M x : ℂ)

/-- Proposition 6.5 and Theorem 3.2(ii): both the elapsed
time per momentum turn and its normalized mean, at every interior level. -/
structure MomentumMean : Prop where
  period : ∀ f x, x ∈ band →
    (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) = 4*K x
  mean : MeanMeasurement

theorem mean_interface : MomentumMean := by
  -- Proposition 6.5, Steps 1--3: integrate all node images, close them
  -- at one physical point, apply Lemma 6.4(ii), and calibrate at zero.
  -- MomentumMeanProof follows those steps without physical_circuits.
  have hperiod : ∀ f x, x ∈ band →
      (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) = 4*K x :=
    fun f => ProveWalk.momentum_period f
  refine ⟨hperiod, ?_⟩
  intro f x hx
  -- Last line of Proposition 6.5: divide the period by 2*pi.
  unfold B
  simp only [Int.cast_zero, neg_zero, zero_mul, phase, Complex.ofReal_zero,
    Complex.exp_zero, one_mul]
  rw [intervalIntegral.integral_ofReal, hperiod f x hx]
  unfold M
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ]
  <;> ring

/-- Proposition 7.3: an actual simple reflection-fixed level
orbit, parametrized by positive elapsed time, with its least period and every
Poisson/Fourier readout. Meromorphic germs retain the one-channel states. -/
structure RotationCircle (f : Flux) (x : ℝ) where
  T : ℝ
  positive_period : 0 < T
  w : ℝ → ℂ
  continuous : Continuous w
  periodic : Function.Periodic w T
  disk : ∀ v, ‖w v‖ < 1
  varies : ∃ a ∈ Icc 0 T, ∃ b ∈ Icc 0 T, w a ≠ w b
  odd_imaginary : Odd f.q → ∀ v, (w v).re = 0
  even_real : Even f.q → ∀ v, (w v).im = 0
  even_sign : Even f.q → ∀ v, realSign (w v).re = realSign (chi f*x)
  mean_time : T/(2*Real.pi) = M x
  height : (2*Real.pi : ℂ)⁻¹ * (∫ v in (0:ℝ)..T, (1+w v)/(1-w v)) = (g f x : ℂ)
  reciprocal_height :
    (2*Real.pi : ℂ)⁻¹ * (∫ v in (0:ℝ)..T, (1-w v)/(1+w v)) = (g f (-x) : ℂ)
  layers : ∀ ℓ : ℤ, B f ℓ (4*x) =
    (2*Real.pi : ℂ)⁻¹ * ∫ v in (0:ℝ)..T, w v^ℓ.natAbs
  /- Proposition 7.3: elapsed time is on the actual complex
  level orbit; its period is least, and the full scan is the Poisson integral. -/
  orbit : Preprint.CompleteLevelOrbit f x
  orbit_w : ∀ v : ℝ, w v = orbit.w v
  elapsed_period : T = 4*K x
  least_period : ∀ s : ℝ, 0 < s → Preprint.OrbitPeriod orbit s → T ≤ s
  orbit_period : Preprint.OrbitPeriod orbit T
  fixed : ∀ᶠ t in 𝓝[≠] (0:ℂ),
    (orbit.u (conj t),orbit.z (conj t)) =
      Preprint.complexReflection f (orbit.u t,orbit.z t)
  simple : ∀ a b : ℝ,
    ((fun t : ℂ => (orbit.u (t+a),orbit.z (t+a))) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (orbit.u (t+b),orbit.z (t+b)))) → ∃ n : ℤ, a-b = n*T
  poisson : ∀ k : ℝ, R f k (4*x) = (2*Real.pi)⁻¹ *
    ∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖phase (-k)-w v‖^2

/-- Section 7 parity paragraph: every odd-q reflection circle
passes through zero. The vanishing first Fourier moment and continuity
give zero attainment on one full elapsed-time period. -/
theorem rotation_circle_odd_zero (f : Flux) (x : ℝ) (_hx0 : 0 < |x|) (hx : |x| < 1)
    (Γ : RotationCircle f x) (hq : Odd f.q) : ∃ v ∈ Icc 0 Γ.T, Γ.w v=0 := by
  have ht : |4*x|<4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have he := Γ.layers (1:ℤ)
  have hB := prop11_odd_layers f hq 1 (by decide) (4*x) ht
  simp only [Int.natAbs_one,pow_one,hB] at he
  have hmean : (∫ v in (0:ℝ)..Γ.T, Γ.w v)=0 := by
    apply (mul_eq_zero.mp he.symm).resolve_left
    exact inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact PoissonSteps.imaginary_zero_of_mean_zero Γ.w Γ.T Γ.positive_period Γ.continuous
    (Γ.odd_imaginary hq) hmean

def CircleMeasurement : Prop :=
  ∀ f x, 0 < |x| → |x| < 1 → Nonempty (RotationCircle f x)

/-- Proposition 7.3: existence, and the assertion for EVERY regular reflection
fixed point, including resolved one-channel initial states. -/
def ReflectionMeasurement : Prop := CircleMeasurement ∧
  ∀ (f : Flux) (x : ℝ), 0 < |x| → |x| < 1 →
    (∃ g : Preprint.LevelGerm f x, Preprint.FixedGerm g) ∧
    ∀ g : Preprint.LevelGerm f x, Preprint.FixedGerm g →
      ∃ Γ : RotationCircle f x,
        Γ.orbit.u =ᶠ[𝓝[≠] (0:ℂ)] g.u ∧ Γ.orbit.z =ᶠ[𝓝[≠] (0:ℂ)] g.z

/-! Corollary B.3. These are coefficientwise constant terms
of a formal resolvent series, rather than the constant term of a rational
function expanded in a different domain. -/
theorem phase_torus_moments (f : Flux) (d : ℕ) :
    CT (CT (Dsymbol f^d)) = (returnCount d : ℂ) ∧
    returnCount (2*d) = (Nat.choose (2*d) d)^2 ∧ returnCount (2*d+1) = 0 := by
  -- Corollary B.3: sum the displayed displaced-walk primitives over
  -- actual nodes and both signs, descend their rational coefficients,
  -- and take the iterated constant term of their logarithmic derivatives.
  refine ⟨?_, ?_, ?_⟩
  · exact ProveWalk.phase_torus_moment_proof f d
  -- The lattice-return counts are the parity cases of (2.3).
  · simp [returnCount, even_two_mul]
  · simp [returnCount, Nat.not_even_two_mul_add_one]

theorem phase_torus_resolvent (f : Flux) (t : ℝ) (ht : |t| < 4) :
    HasSum (fun d : ℕ => CT (CT (Dsymbol f^d))*(t/16 : ℂ)^d) (B f 0 t) ∧
    B f 0 t = (M (t/4) : ℂ) := by
  -- Corollary B.3, final paragraph: sum the coefficientwise constant terms,
  -- compare the lattice-return series (2.3), and use Proposition 6.5.
  have hx : t/4 ∈ band := by
    obtain ⟨htlo, hthi⟩ := abs_lt.mp ht
    constructor <;> linarith
  have hmean : B f 0 t = (M (t/4) : ℂ) := by
    convert mean_interface.mean f (t/4) hx using 1 <;> congr 1 <;> ring
  refine ⟨?_, hmean⟩
  rw [hmean]
  have hs := Complex.hasSum_ofReal.mpr (reference_returns (t/4) hx)
  convert hs using 1
  funext d
  rw [(phase_torus_moments f d).1]
  push_cast
  congr 2
  ring

def scanAt (f : Flux) (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (f.q/(2*|Real.sin k|)) •
    Measure.map (fun θ => (D f (rapidity k) (phase θ)).re/4)
      (volume.restrict (Ioc 0 (2*Real.pi)))
def cylinderScan (f : Flux) : Measure ℝ :=
  Measure.bind ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi)))
    (scanAt f)

/-- §6: the cylinder mean on the open band is the given reference mean. -/
theorem prop2_cylinder_band_identity (f : Flux) :
    (cylinderScan f).restrict band=(densityMeasure wholeProfile).restrict band :=
  FoldProofs.averagedPhaseScan_band f (fun x hx => mean_interface.mean f x hx)

/-- §6: individual levels, in particular the two edges, carry no cylinder mass. -/
theorem prop2_cylinder_level_null (f : Flux) (s : ℝ) : cylinderScan f {s}=0 :=
  FoldProofs.averagedPhaseScan_level_null f s

/-! Appendix A's concrete objects live before the site-observable proofs so
the L¹/window theorem can be used in the height-distribution argument. -/
def wrapProbability : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))
def wrapTorus : Measure (ℝ × ℝ) := wrapProbability.prod wrapProbability
def blockSiteLaw (f : Flux) (a b : ℝ) : Measure ℝ :=
  (f.q : ℝ≥0∞)⁻¹ •
    ∑ z ∈ (Hblock f a (b/f.q)).charpoly.roots.toFinset,
      ((Hblock f a (b/f.q)).charpoly.roots.count z : ℝ≥0∞) • Measure.dirac z.re
def harperSiteLaw (f : Flux) : Measure ℝ :=
  Measure.bind wrapTorus (fun a => blockSiteLaw f a.1 a.2)
def squareSiteLaw : Measure ℝ :=
  Measure.map (fun a : ℝ × ℝ => 2*Real.cos a.1+2*Real.cos a.2) wrapTorus
def squareSiteGreen (t : ℂ) : ℂ := ∫ s : ℝ, (t-s)⁻¹ ∂squareSiteLaw
def harperSiteGreen (f : Flux) (E : ℂ) : ℂ :=
  ∫ s : ℝ, (E-s)⁻¹ ∂harperSiteLaw f
def squareSiteDensity (t : ℝ) : ℝ :=
  if |t| < 4 then K (Real.sqrt (1-(t/4)^2))/(2*Real.pi^2) else 0

def harperPeriodTransfer (f : Flux) (E φ : ℝ) : Mat₂ ℂ :=
  ordered (fun j => !![((E-2*Real.cos (2*Real.pi*frequency f*j+φ):ℝ):ℂ), -1; 1, 0]) f.q
def eastLyapunov (f : Flux) (E : ℝ) : ℝ :=
  (2*Real.pi*f.q)⁻¹ * ∫ φ in (0:ℝ)..2*Real.pi,
    Real.log (spectralRadius ℂ
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (harperPeriodTransfer f E φ))).toReal
def transferGrowth (s : ℝ) : ℝ :=
  if 2 < |s| then Real.log (|s|/2+Real.sqrt ((s/2)^2-1)) else 0
def lyapunovHeight (t : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, transferGrowth (t-2*Real.cos φ)

end HarperSquare
