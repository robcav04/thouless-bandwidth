import HarperSquare.Foundations.Operator
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! The objects of the preprint, Sections 1–9. No physical quantity is an
unconstrained parameter, and the density and clock are defined independently. -/
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-- Reduced representatives, including 0/1. -/
structure Flux where
  p : ℕ
  q : ℕ
  q_pos : 0 < q
  reduced : Nat.Coprime p q
  p_lt : p < q

def frequency (f : Flux) : ℝ := (f.p : ℝ) / f.q
def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def phase (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
def omega (f : Flux) : ℂ := phase (2 * Real.pi * frequency f)
def chi (f : Flux) : ℝ := Real.cos (Real.pi * f.q / 2)
def catalan : ℝ := ∑' n : ℕ, (-1 : ℝ)^n / (2 * n + 1 : ℝ)^2
def target : ℝ := 32 * catalan / Real.pi
def band : Set ℝ := Ioo (-1) 1
def closedBand : Set ℝ := Icc (-1) 1
def exterior : Set ℝ := {x | 1 < |x|}
def delta (x ψ : ℝ) : ℝ := Real.sqrt (1 - x^2 * Real.sin ψ^2)
def K (x : ℝ) : ℝ := ∫ ψ in (0 : ℝ)..Real.pi / 2, (delta x ψ)⁻¹
def M (x : ℝ) : ℝ := (2 / Real.pi) * K x
def Kperp (x : ℝ) : ℝ := K (Real.sqrt (1 - x^2))
def squarePeriod (x : ℝ) : ℝ := 4 * K x
/-- Real boundary-value representative; endpoints are immaterial to energy measure. -/
def wholeProfile (x : ℝ) : ℝ :=
  if |x| < 1 then M x else if 1 < |x| then M (1/x) / |x| else 0
def returnCount (d : ℕ) : ℕ := if Even d then (Nat.choose d (d/2))^2 else 0
def bin (n : ℕ) : ℝ := (Nat.choose (2*n) n : ℝ) / 4^n

abbrev Amplitudes := (ℤ × ℤ) → ℂ
def east : Module.End ℂ Amplitudes where
  toFun a s := a (s.1 + 1, s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def west : Module.End ℂ Amplitudes where
  toFun a s := a (s.1 - 1, s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def north (f : Flux) : Module.End ℂ Amplitudes where
  toFun a s := omega f ^ s.1 * a (s.1, s.2 + 1)
  map_add' _ _ := by ext s; exact mul_add _ _ _
  map_smul' _ _ := by ext s; exact mul_left_comm _ _ _
def south (f : Flux) : Module.End ℂ Amplitudes where
  toFun a s := omega f ^ (-s.1) * a (s.1, s.2 - 1)
  map_add' _ _ := by ext s; exact mul_add _ _ _
  map_smul' _ _ := by ext s; exact mul_left_comm _ _ _
def squareHarper (f : Flux) : Module.End ℂ Amplitudes := east + north f + west + south f
/-- The bounded north-Fourier fibre, momentum measured in radians. -/
def harperOperator (f : Flux) (kNorth : ℝ) :=
  AubryAndre.almostMathieu (frequency f) 1 (kNorth / (2*Real.pi))
def fullSpectrum (f : Flux) : Set ℝ :=
  {E | ∃ kNorth : ℝ, (E : ℂ) ∈ spectrum ℂ (harperOperator f kNorth)}
def spectralLength (f : Flux) : ℝ≥0∞ := volume (fullSpectrum f)
def bandwidth (f : Flux) : ℝ := (f.q : ℝ) * (spectralLength f).toReal

abbrev Block (f : Flux) := Matrix (Fin f.q) (Fin f.q) ℂ
/-- Samples the east neighbour, with the wrap in the last row; q=1,2
coincident forward/backward entries are added, never overwritten. -/
def blockU (f : Flux) (eastAngle : ℝ) : Block f := fun j m =>
  if m.val = (j.val+1) % f.q then
    if j.val+1 = f.q then phase eastAngle else 1 else 0
def blockV (f : Flux) (kNorth : ℝ) : Block f :=
  Matrix.diagonal fun j => phase (2*Real.pi*frequency f*j.val + kNorth)
def Hblock (f : Flux) (eastAngle kNorth : ℝ) : Block f :=
  blockU f eastAngle + blockV f kNorth +
    (blockU f eastAngle).conjTranspose + (blockV f kNorth).conjTranspose
def chord (f : Flux) (j : ℕ) : ℝ := ‖1 - omega f ^ j‖
def openPath (f : Flux) : Matrix (Fin f.q) (Fin f.q) ℝ := fun j m =>
  if m.val = j.val+1 then chord f m.val else
    if j.val = m.val+1 then chord f j.val else 0
/-- The monic open-path characteristic polynomial; Proposition 2.1 identifies it
with the wrap-independent Chambers polynomial. -/
def P (f : Flux) : Polynomial ℝ := (openPath f).charpoly
def levelRoots (f : Flux) (x : ℝ) : Finset ℝ :=
  ((P f - Polynomial.C (4*x)).roots).toFinset
def rootWeight (f : Flux) (e : ℝ) : ℝ := (f.q : ℝ) / |(P f).derivative.eval e|
/-- Canonical real-root representative, also outside the band. At critical
levels inverse-zero is totalised; these finitely many values have zero measure. -/
def g (f : Flux) (x : ℝ) : ℝ := ∑ e ∈ levelRoots f x, rootWeight f e
def energyMeasure (f : Flux) : Measure ℝ :=
  ENNReal.ofReal ((f.q : ℝ)/4) • Measure.map (fun E => (P f).eval E / 4) volume
def densityMeasure (h : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (h x))
def weightedHeight (f : Flux) (x : ℝ) : ℝ := Real.sqrt (1-x^2) * g f x
def edgeHeight (f : Flux) (upper : Bool) : ℝ :=
  if upper then limUnder (𝓝[<] (1:ℝ)) (weightedHeight f)
  else limUnder (𝓝[>] (-1:ℝ)) (weightedHeight f)
/-- Proposition 9.2 uses the reciprocal exterior coordinate λ=1/x_ext.
The point λ=0 represents infinity in the boundary compactification, not
a real-field value of 1/0. See `EdgeSteps.reciprocal_zero_at_infinity`.
The density is with respect to positive Lebesgue measure on both
components 0<|λ|<1, corresponding to the printed absolute |dλ|. -/
def foldDensity (f : Flux) (lam : ℝ) : ℝ :=
  if 0 < |lam| ∧ |lam| < 1 then g f (1/lam) / (Real.pi * Real.sqrt (1-lam^2)) else 0
/-- The exterior density and the two individual tip atoms. Reciprocal
infinity (λ=0) has no atom; the zero value in `foldDensity` is only a
measure-zero convention. -/
def fold (f : Flux) : Measure ℝ := densityMeasure (foldDensity f) +
  ENNReal.ofReal (edgeHeight f false / 2) • Measure.dirac (-1) +
  ENNReal.ofReal (edgeHeight f true / 2) • Measure.dirac 1
def referenceFold : Measure ℝ := densityMeasure fun lam =>
  if |lam| < 1 then |lam| * M lam / (Real.pi * Real.sqrt (1-lam^2)) else 0
def foldTransform (μ : Measure ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (1-x^2) * ∫ lam, (1-lam*x)⁻¹ ∂μ
def taylor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (d : ℕ) : F := (Nat.factorial d : ℝ)⁻¹ • iteratedDeriv d h 0
def error (f : Flux) (x : ℝ) : ℝ := g f x - M x
def centreError (f : Flux) (d : ℕ) : ℝ := taylor (error f) d
def Lambda (f : Flux) : ℝ := 1 + Real.log f.q
def sublevelLength (f : Flux) (t : ℝ) : ℝ :=
  (volume {E : ℝ | |(P f).eval E| ≤ t}).toReal
def sublevelExcess (f : Flux) (t : ℝ) : ℝ :=
  (f.q : ℝ)*sublevelLength f t - (4/Real.pi)*∫ s in (0:ℝ)..t, K (s/4)

/-- Uniformity in p is encoded directly, with a single threshold for all fluxes. -/
def UniformlyTendsToZero (a : Flux → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q → |a f| < ε
def UniformlyTendsToZeroE (a : Flux → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q → a f < ENNReal.ofReal ε
def UniformOrder (a b : Flux → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q → |a f| ≤ C * b f
def lpError (f : Flux) (τ : ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  eLpNorm (error f) (ENNReal.ofReal τ) (volume.restrict s)
def weightedError (f : Flux) : ℝ :=
  sSup {a : ℝ | ∃ x ∈ band, a = |Real.sqrt (1-x^2) * error f x|}
abbrev Mat₂ (F : Type*) := Matrix (Fin 2) (Fin 2) F
def rowOver {F : Type*} [Field F] (ω u z Y : F) (j : ℕ) : Mat₂ F :=
  !![(u+u⁻¹)/z, u-ω^j*Y/u; u-(ω^j*Y)⁻¹/u, (u+u⁻¹)*z]
def ordered {F : Type*} [Field F] (A : ℕ → Mat₂ F) : ℕ → Mat₂ F
  | 0 => 1
  | n+1 => A n * ordered A n
def Frow (f : Flux) (u z Y : ℂ) (j : ℕ) : Mat₂ ℂ := rowOver (omega f) u z Y j
def transfer (f : Flux) (u z Y : ℂ) : Mat₂ ℂ := ordered (Frow f u z Y) f.q
def D (f : Flux) (u z : ℂ) : ℂ := (transfer f u z (-1)).trace
def relativeWrap (f : Flux) (Y : ℂ) : ℂ := (-1 : ℂ)^(f.q+1) * Y^f.q
def rapidity (k : ℝ) : ℝ := Real.cos (k/2) / Real.sin (k/2)
def layerMultiplier (u : ℂ) : ℂ := (u-Complex.I)/(u+Complex.I)
def control (w : ℂ) : ℂ := Complex.I*(1+w)/(1-w)
def r (u : ℂ) : ℂ := u+u⁻¹
def swap (f : Flux) (A : Block f) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  fun i j => if i.1 = j.1 then 0 else if i.1 then A.conjTranspose i.2 j.2 else A i.2 j.2
def pulse (f : Flux) (A : Block f) (k : ℝ) :=
  (Real.cos (k/2) : ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) +
    ((Real.sin (k/2) : ℂ)*Complex.I) • swap f A
def tick (f : Flux) (eastAngle kNorth k : ℝ) :=
  pulse f (blockU f eastAngle) k * pulse f (blockV f kNorth) k *
    (-Complex.I) • swap f 1
def tiedTick (f : Flux) (k t : ℝ) := tick f (Real.arccos (t/4))
  (Real.arccos (t/4)/(f.q : ℝ)) k
def tickRoots (f : Flux) (k t : ℝ) : Finset ℂ := (tiedTick f k t).charpoly.roots.toFinset
def Dtheta (f : Flux) (u z : ℂ) : ℂ := Complex.I*z*deriv (D f u) z
def Drho (f : Flux) (u z : ℂ) : ℂ := u*deriv (fun a => D f a z) u
def phaseSlope (f : Flux) (k : ℝ) (z : ℂ) : ℝ := (1 / Dtheta f (rapidity k) z).re
def elapsedSlope (f : Flux) (k : ℝ) (z : ℂ) : ℝ :=
  -(4*f.q : ℝ)/Real.sin k * phaseSlope f k z
def runningR (f : Flux) (k t : ℝ) : ℝ :=
  (2*f.q : ℝ)/|Real.sin k| * ∑ z ∈ tickRoots f k t, |phaseSlope f k z|
/-- Stops are limits of the physical scan, not assigned the desired heights. -/
def R (f : Flux) (k t : ℝ) : ℝ :=
  if Real.sin k = 0 then limUnder (𝓝[≠] k) (fun a => runningR f a t) else runningR f k t
def elapsed (f : Flux) (θ : ℝ → ℝ → ℝ) (t a b : ℝ) : ℝ :=
  ∫ k in a..b, -(4*f.q : ℝ)/Real.sin k * deriv (θ k) t
def B (f : Flux) (ℓ : ℤ) (t : ℝ) : ℂ :=
  (2*Real.pi : ℂ)⁻¹ * ∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k) * (R f k t : ℂ)
def layerTaylor (f : Flux) (ℓ : ℤ) (d : ℕ) : ℂ := taylor (B f ℓ) d

def openOver {F : Type*} [Field F] (ω u z : F) (q : ℕ) : Mat₂ F :=
  (q : F)⁻¹ • ordered (fun j => rowOver ω u z (-1) (j+1)) (q-1)
def O (f : Flux) (u z : ℂ) : Mat₂ ℂ := openOver (omega f) u z f.q
def S (f : Flux) (u z : ℂ) : ℂ :=
  (O f u z) 0 0/z + 2*(O f u z) 0 1 + z*(O f u z) 1 1
/-- Formal Laurent coefficient at zero; uses the actual rational-function embedding. -/
def ratCoeff {F : Type*} [Field F] (a : RatFunc F) (n : ℤ) : F :=
  (a : LaurentSeries F).coeff n
def CT {F : Type*} [Field F] (a : RatFunc F) : F := ratCoeff a 0
def Dsymbol (f : Flux) : RatFunc (RatFunc ℂ) :=
  (ordered (fun j => rowOver (algebraMap ℂ _ (omega f))
    (algebraMap (RatFunc ℂ) _ RatFunc.X) RatFunc.X (-1) j) f.q).trace
def complexCoeff (h : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n h 0 / (Nat.factorial n : ℂ)
def LegendreValue : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, a => a
  | n+2, a => ((2*n+3 : ℕ) : ℝ)/(n+2 : ℕ)*a*LegendreValue (n+1) a -
      ((n+1 : ℕ) : ℝ)/(n+2 : ℕ)*LegendreValue n a
def zOdd (f : Flux) : ℂ := omega f ^ (-((f.q-1)/2 : ℤ)^2)
def oddLift (f : Flux) : ℕ := if Odd f.p then f.p else f.p+f.q
def reciprocityPhase (f : Flux) : ℂ := phase (-Real.pi*oddLift f/f.q)
def beta (f : Flux) : ℂ := Complex.I^(f.q-1)
def kappa (f : Flux) (α : ℝ) : ℂ :=
  if Odd f.q then (Real.sin α / 2 : ℝ) else 1/(2*beta f)
def inputZ (f : Flux) (α : ℝ) : ℂ :=
  if Odd f.q then zOdd f * (Real.sin (α/2)/Real.cos (α/2) : ℝ)
  else Complex.exp (beta f * α)
def inputW (f : Flux) (C α : ℝ) : ℂ := -Complex.I*kappa f α*C/f.q
def hop (z : ℂ) : ℂ := z+z⁻¹
/-! The physical cancelled-bond realisation, used by §5 before the examples.
The two coincident pulses cancel on the bond from q-1 to 0. -/
def cutEast (f : Flux) : Block f := fun j m =>
  if j.val = (m.val+1)%f.q then 1 else 0
def cutNorth (f : Flux) : Block f := fun j m =>
  if j.val = (m.val+1)%f.q then -omega f^(-((m.val:ℤ)+1)) else 0
def reflectingTick (f : Flux) (k : ℝ) :=
  pulse f (cutEast f) k * pulse f (cutNorth f) k * (-Complex.I) • swap f 1
abbrev EndVector (f : Flux) := (Bool × Fin f.q) → ℂ
def drivenEndIndex (f : Flux) : Bool × Fin f.q := (true, ⟨0,f.q_pos⟩)
def drivenEnd (f : Flux) : EndVector f := Pi.single (drivenEndIndex f) 1
def endProbability (f : Flux) (ψ : EndVector f) : ℝ :=
  ‖dotProduct (star (drivenEnd f)) ψ‖^2
end HarperSquare
