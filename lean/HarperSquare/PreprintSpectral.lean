import HarperSquare.EdgeSteps.TouchInverseSlopes
import HarperSquare.BlockSteps.CentralAngle
import HarperSquare.ProveSite.CutCalibration
import HarperSquare.ProveSite.CentralPath
import HarperSquare.ProveSite.StopFamily
import HarperSquare.ProveSite.Rephasing
import HarperSquare.ProveSite.Cut
import HarperSquare.ProveSite.Reference
import HarperSquare.ProveSite.Laurent
import HarperSquare.ProveSite.ComplexPath
import HarperSquare.ProveEdges.ContourSum
import HarperSquare.Supplement
import HarperSquare.ProveEdges.ParitySides
import HarperSquare.ProveEdges.Schwarz
import HarperSquare.ProveEdges.WrapBounds
import HarperSquare.ProveEdges.PositiveCoefficients
import HarperSquare.ProveSiteRes.Centre
import HarperSquare.ProveSiteRes.Edges
import HarperSquare.ProveSiteRes.CentralBoundary
import HarperSquare.ProveSiteRes.Composition
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Additional clauses of the preprint's spectral statements. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare
namespace Preprint

/-- Proposition 5.1: Laurent polynomial means an actual finite integer-power
expansion in the nonzero coordinates u,z, not merely an unspecified rational function. -/
theorem period_trace_laurent (f : Flux) :
    ∃ a : (ℤ × ℤ) →₀ ℂ, ∀ u z : ℂ, u ≠ 0 → z ≠ 0 →
      D f u z = a.sum (fun n c => c*u^n.1*z^n.2) := by
  -- Proposition 5.1, Step 2: expand the finite transfer product and trace.
  exact ProveSite.period_trace_expansion f

/-- Lemma 2.2: a diagonal unitary site rephasing of the actual cancelled-bond block. -/
theorem cut_path_rephasing (f : Flux) :
    ∃ d : Fin f.q → ℂ, (∀ j, ‖d j‖ = 1) ∧
      (Matrix.diagonal d).conjTranspose*
        (cutEast f+cutNorth f+(cutEast f).conjTranspose+(cutNorth f).conjTranspose)*
          Matrix.diagonal d = (openPath f).map (algebraMap ℝ ℂ) := by
  -- Lemma 2.2, Step 1: cancel the seam and rephase successive bonds
  -- by their unit phases, keeping the diagonal unitary as a witness.
  exact ProveSite.cut_rephasing f

/-- Lemma 2.2(i): both corner cofactors at arbitrary complex energy. -/
theorem path_both_corner_cofactors (f : Flux) (E : ℂ) :
    let A := E • (1 : Block f)-(openPath f).map (algebraMap ℝ ℂ)
    A.adjugate (firstSite f) (lastSite f) = (f.q:ℂ) ∧
    A.adjugate (lastSite f) (firstSite f) = (f.q:ℂ) := by
  -- Lemma 2.2, Step 1: the triangular corner minor and its transpose.
  exact ProveSite.complex_path_corners f E

/-- Lemma 2.2(ii): arbitrary complex normalized eigenmode, with probabilities
at both endpoints, rather than only a chosen real eigenvector. -/
theorem cut_endpoint_probabilities_complex (f : Flux) (E : ℝ)
    (hE : (P f).eval E = 0) (ψ : Fin f.q → ℂ)
    (hψ : ((openPath f).map (algebraMap ℝ ℂ)).mulVec ψ = (E:ℂ) • ψ)
    (hn : ∑ j, ‖ψ j‖^2 = 1) :
    ‖ψ (firstSite f)‖^2 = rootWeight f E ∧
    ‖ψ (lastSite f)‖^2 = rootWeight f E := by
  -- Lemma 2.2, Step 1: the simple-mode residue and reflection identity
  -- extends homogeneously to complex amplitudes by real and imaginary parts.
  exact ProveSite.complex_path_endpoint_probabilities f E hE ψ hψ hn

/-- Lemma 2.2(ii), the displayed identity at complex energy and real level. -/
theorem directed_link_complex_energy (f : Flux) (t : ℝ) (E : ℂ) :
    (linkedPath f (t/f.q)).charpoly.eval₂ (algebraMap ℝ ℂ) E =
      (P f).eval₂ (algebraMap ℝ ℂ) E-t := by
  -- Lemma 2.2, Step 2: the same rank-one determinant expansion is a
  -- polynomial identity, so it also holds at complex energy.
  have hp : (linkedPath f (t/f.q)).charpoly = P f - C t := by
    apply Polynomial.funext
    intro e
    rw [prop1_directed_link]
    simp only [eval_sub, eval_C]
    have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
    field_simp
  rw [hp, eval₂_sub, eval₂_C]
  rfl

/-- Lemma 2.2(ii): existence of the local moving energy at every simple root. -/
theorem directed_link_local_branch (f : Flux) (t E : ℝ)
    (hE : (P f).eval E = t) (hd : (P f).derivative.eval E ≠ 0) :
    ∃ e : ℝ → ℝ, AnalyticAt ℝ e (t/f.q) ∧ e (t/f.q) = E ∧
      (∀ᶠ s in 𝓝 (t/f.q), (linkedPath f s).charpoly.eval (e s) = 0) ∧
      HasDerivAt e ((f.q:ℝ)/(P f).derivative.eval E) (t/f.q) ∧
      |deriv e (t/f.q)| = rootWeight f E := by
  -- Lemma 2.2, Step 2: continue the simple root of P(e)-q*s=0
  -- analytically, then differentiate this exact level equation.
  let F : ℝ × ℝ → ℝ := fun se => (P f).eval se.2 - (f.q:ℝ)*se.1
  have ha : AnalyticAt ℝ F (t/f.q,E) :=
    (analyticAt_snd.aeval_polynomial (P f)).sub (analyticAt_const.mul analyticAt_fst)
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hz : F (t/f.q,E) = 0 := by
    dsimp [F]
    rw [hE]
    field_simp
    ring
  have hdF : HasDerivAt (fun e : ℝ => F (t/f.q,e))
      ((P f).derivative.eval E) E := by
    change HasDerivAt (fun e : ℝ => (P f).eval e - (f.q:ℝ)*(t/f.q))
      ((P f).derivative.eval E) E
    exact ((P f).hasDerivAt E).sub_const _
  obtain ⟨e,he,hea,helevel,_⟩ := StopProofs.analytic_simple_real_root
    F (t/f.q) E ((P f).derivative.eval E) ha hz hdF hd
  have hl : ∀ᶠ s in 𝓝 (t/f.q), (P f).eval (e s) = f.q*s := by
    filter_upwards [helevel] with s hs
    exact sub_eq_zero.mp hs
  have hleft := ((P f).hasDerivAt (e (t/f.q))).comp (t/f.q)
    hea.differentiableAt.hasDerivAt
  rw [he] at hleft
  have hright : HasDerivAt (fun s : ℝ => (f.q:ℝ)*s) (f.q:ℝ) (t/f.q) :=
    by simpa using (hasDerivAt_id (t/f.q)).const_mul (f.q:ℝ)
  have hmul := hleft.unique (hright.congr_of_eventuallyEq hl)
  have hder : deriv e (t/f.q) = (f.q:ℝ)/(P f).derivative.eval E := by
    apply (eq_div_iff hd).mpr
    simpa only [mul_comm] using hmul
  refine ⟨e,hea,he,?_,?_,?_⟩
  · filter_upwards [hl] with s hs
    rw [prop1_directed_link, hs]
    ring
  · simpa only [hder] using hea.differentiableAt.hasDerivAt
  · exact ProveSite.level_link_sensitivity f t E hd e
      hea.differentiableAt.hasDerivAt he hl

/-- Proposition 5.3: the specified forward channel e₀⁽¹⁾ (Bool=false),
as opposed to relying on an unmentioned choice of the driven end. -/
theorem forward_channel_calibration (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0)
    (ζ : ℂ) (ψ : EndVector f)
    (hψ : (reflectingTick f k).mulVec ψ = ζ • ψ)
    (hn : ∑ j, ‖ψ j‖^2 = 1) :
    (2*f.q:ℝ)/|Real.sin k| * |phaseSlope f k ζ| =
      ‖ψ (false,⟨0,f.q_pos⟩)‖^2 ∧
    ‖ψ (false,⟨0,f.q_pos⟩)‖^2 = endProbability f ψ := by
  -- Proposition 5.3: triangular backward Schur complement and forward
  -- rank-one link; simple-unitary perturbation; simultaneous reversal
  -- and channel exchange; finally the specified forward endpoint row.
  simpa only [firstSite] using ProveSite.forward_calibration f k hk ζ ψ hψ hn

/-- Proposition 5.3: zero-level time over one momentum turn. -/
theorem zero_scan_time (f : Flux) :
    (∫ k in (0:ℝ)..2*Real.pi, R f k 0) = 2*Real.pi := by
  -- Proposition 5.3: completeness at the calibrated forward endpoint,
  -- extend the constant scan through the stops, and integrate one turn.
  exact ProveSite.calibrated_zero_time f

/-- Lemma 5.2: the literal rank-one cut factorization and both vanishing values. -/
theorem cut_factorization (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    Frow f u z (-1) 0 = (r u/z) • Matrix.vecMulVec ![1,z] ![1,z] ∧
    D f u z = (r u/z)*dotProduct ![1,z]
      ((ordered (fun j => Frow f u z (-1) (j+1)) (f.q-1)).mulVec ![1,z]) ∧
    (r u ≠ 0 → (Frow f u z (-1) 0).rank = 1) ∧
    D f Complex.I z = 0 ∧ D f (-Complex.I) z = 0 := by
  -- Lemma 5.2: factor the cancelled first row, take the finite-product
  -- trace, and set r=u+1/u=0 at each of the two imaginary values.
  exact ProveSite.cut_factorization f u z hz

/-- Proposition 3.1: the unique increasing branch for every energy at each stop. -/
theorem stopped_increasing_slopes (f : Flux) (x : ℝ) (hx : |x| < 1)
    (C : IncreasingBranches f (4*x)) :
    (∀ E : ℝ, (P f).eval E = 4*x → ∃! j : Fin f.q,
      deriv (C.z j) 0 = (E:ℂ)/4 ∧ C.speed j 0 = rootWeight f E ∧
      (deriv (C.z j) 0/(Complex.I*C.z j 0)).re =
        -realSign ((P f).derivative.eval E)*E/4) ∧
    (∀ E : ℝ, (P f).eval E = -4*x → ∃! j : Fin f.q,
      deriv (C.z j) Real.pi = -reciprocityPhase f*(E:ℂ)/4 ∧
      C.speed j Real.pi = rootWeight f E ∧
      (deriv (C.z j) Real.pi/(Complex.I*C.z j Real.pi)).re =
        -realSign ((P f).derivative.eval E)*E/4) := by
  -- Proposition 3.1, increasing-branch clause: match positive energy-labelled stopped germs to
  -- the supplied analytic family. At pi, use the reciprocal zero-stop
  -- charts at level -4*x; differentiating delta/z(pi-k) gives -delta*E/4.
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  constructor
  · intro E hE
    exact ProveSite.running_zero_slopes f (4*x) ht (ProveSite.runningFamily C) E hE
  · intro E hE
    exact ProveSite.running_pi_slopes f (4*x) ht (ProveSite.runningFamily C) E (by simpa using hE)

/-- Lemma 2.2(iii): strict convexity and its strict bandwidth consequence. -/
theorem cut_path_strict (f : Flux) :
    (1 < f.q → StrictConvexOn ℝ band (g f) ∧ 8 < bandwidth f) ∧
    (f.q = 1 → (∀ x : ℝ, g f x = 1) ∧ bandwidth f = 8) ∧
    (Even f.q → chi f*(P f).derivative.derivative.eval 0 < 0 ∧
      Asymptotics.IsBigO (𝓝 (0:ℝ))
        (fun E => 1-chi f*(P f).eval E/4 + chi f*(P f).derivative.derivative.eval 0/8*E^2)
        (fun E => E^4)) := by
  -- Lemma 2.2, Steps 3–4: strict curvature from Rolle, integrate the
  -- supporting tangent, and use the unique critical point in the central
  -- gap. Evenness gives a polynomial remainder divisible by E^4.
  refine ⟨?_,ProveSite.one_site_density_bandwidth f,?_⟩
  · intro hq
    exact ⟨ProveSite.density_strict_convex f hq,ProveSite.bandwidth_strict f hq⟩
  · intro hq
    exact ⟨ProveSite.central_second_neg f hq,ProveSite.central_fourth_remainder f hq⟩

/-- Lemma 2.2, final sentence of Step 4: with signed angle measured
from the touching tip, the two central energies meet linearly. -/
theorem central_tied_wrap_linear (f : Flux) (hq : Even f.q) :
    ∃ (ep em : ℝ → ℝ) (s : ℝ), 0 < s ∧ ep 0 = 0 ∧ em 0 = 0 ∧
      HasDerivAt ep s 0 ∧ HasDerivAt em (-s) 0 ∧
      ∀ᶠ θ in 𝓝 (0:ℝ),
        (P f).eval (ep θ) = 4*chi f*Real.cos θ ∧
        (P f).eval (em θ) = 4*chi f*Real.cos θ := by
  exact BlockSteps.central_angle_branches f hq

/-- Lemma 2.2(ii): link sensitivity at every simple real level, not only t=0. -/
theorem directed_link_sensitivity (f : Flux) (t E : ℝ)
    (hE : (P f).eval E = t) (hd : (P f).derivative.eval E ≠ 0)
    (e : ℝ → ℝ) (he : HasDerivAt e (deriv e (t/f.q)) (t/f.q))
    (h0 : e (t/f.q) = E)
    (hlevel : ∀ᶠ s in 𝓝 (t/f.q), (P f).eval (e s) = f.q*s) :
    |deriv e (t/f.q)| = rootWeight f E := by
  -- Lemma 2.2, Step 2: differentiate P(e(s))=q*s and take moduli.
  exact ProveSite.level_link_sensitivity f t E hd e he h0 hlevel

def slitPlane : Set ℂ := {z | z.im ≠ 0 ∨ |z.re| < 1}
def energyCauchy (f : Flux) (z : ℂ) : ℂ :=
  (f.q:ℂ)/(Real.pi*Complex.I) *
    limUnder atTop (fun a : ℝ => ∫ E in (-a)..a, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹)
def densityCauchy (f : Flux) (z : ℂ) : ℂ :=
  (Real.pi*Complex.I:ℂ)⁻¹ *
    limUnder atTop (fun a : ℝ => ∫ s in (-a)..a, (g f s:ℂ)/(s-z))

/-- Proposition 2.3, including symmetric truncation at q=1, analytic
continuation to the whole slit plane, and every central coefficient bound. -/
theorem cauchy_positive_response (f : Flux) :
    ∃ Υ : ℂ → ℂ, AnalyticOnNhd ℂ Υ slitPlane ∧
      (∀ z ∈ slitPlane, 0 < (Υ z).re) ∧
      (∀ z : ℂ, 0 < z.im → Υ z = energyCauchy f z ∧ Υ z = densityCauchy f z) ∧
      (∀ z : ℂ, 0 < z.im →
        Tendsto (fun a : ℝ => (f.q:ℂ)/(Real.pi*Complex.I)*
          ∫ E in (-a)..a, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) atTop (𝓝 (Υ z)) ∧
        Tendsto (fun a : ℝ => (Real.pi*Complex.I:ℂ)⁻¹*
          ∫ s in (-a)..a, (g f s:ℂ)/(s-z)) atTop (𝓝 (Υ z)) ∧
        (1 < f.q → Integrable (fun E : ℝ => ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹))) ∧
      (∀ x ∈ band, Υ x = (g f x:ℂ)) ∧ Υ 0 = 1 ∧
      taylor (g f) 0 = 1 ∧ (∀ d : ℕ, 1 ≤ d → |taylor (g f) d| ≤ 2) ∧
      (∀ x ∈ band, HasSum (fun d : ℕ => taylor (g f) d*x^d) (g f x)) := by
  -- Proposition 2.3, Step 1: coarea, the upper energy contour, and its
  -- simple-root residues give the upper response. Continue the real
  -- boundary values by Schwarz reflection. The q=1 integral is computed
  -- by symmetric truncation. Step 2 takes Fourier coefficients of the
  -- positive real part on radius r, bounds them by its mean, then r ↑ 1.
  refine ⟨ProveEdges.positiveResponse f, ProveEdges.positiveResponse_analytic f,
    ProveEdges.positiveResponse_positive f, ?_, ProveEdges.positiveResponse_limits f,
    (fun x _ => ProveEdges.positiveResponse_real f x), ProveEdges.positiveResponse_centre f,
    ProveEdges.positiveResponse_taylor f⟩
  intro z hz
  obtain ⟨hE, hg, _⟩ := ProveEdges.positiveResponse_limits f z hz
  have hpi : (Real.pi*Complex.I:ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  constructor
  · symm
    exact ProveEdges.scalar_mul_limUnder _ _ _
      (div_ne_zero (Nat.cast_ne_zero.mpr f.q_pos.ne') hpi) hE
  · symm
    exact ProveEdges.scalar_mul_limUnder _ _ _ (inv_ne_zero hpi) hg

/-- Corollary 3.5, explicit coefficients of the reference Taylor expansion. -/
theorem reference_taylor_coefficients (n : ℕ) :
    taylor M (2*n) = (Nat.choose (2*n) n:ℝ)^2/16^n ∧
    taylor M (2*n+1) = 0 ∧ taylor M 0 = 1 := by
  -- Corollary 3.5: read coefficients from the binomial return series (2.3).
  exact ProveSite.reference_taylor_explicit n

/-- §§1,3,9: reference lower bound, logarithmic tips, and vanishing
edge-weighted reference profile used in the whole-band limit deduction. -/
theorem reference_basic_facts :
    M 0 = 1 ∧ (∀ x ∈ band, 1 ≤ M x) ∧
    Tendsto M (𝓝[<] (1:ℝ)) atTop ∧ Tendsto M (𝓝[>] (-1:ℝ)) atTop ∧
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[>] (-1:ℝ)) (𝓝 0) := by
  -- §§1,3,9: compare the elliptic integrand with 1 and with
  -- 1/(sqrt(1-x²)+π/2-ψ); combine the logarithmic lower tip bound
  -- with the logarithmic upper bound for the two weighted limits.
  exact ProveSite.reference_basic_facts

/-- Proposition 2.3: (2.5), equivalent monotonicities,
the paired tip estimate (2.6), and its b = 0 consequence. -/
theorem edge_propagation (f : Flux) :
    (∀ x₀ x : ℝ, -1 < x₀ → x₀ ≤ x → x < 1 →
      (1-x)/(1-x₀)*weightedHeight f x₀ ≤ weightedHeight f x ∧
      weightedHeight f x ≤ (1+x)/(1+x₀)*weightedHeight f x₀) ∧
    MonotoneOn (fun x => weightedHeight f x/(1-x)) band ∧
    AntitoneOn (fun x => weightedHeight f x/(1+x)) band ∧
    (∀ σ b y : ℝ, (σ = -1 ∨ σ = 1) → 0 ≤ b → b ≤ y → y < 1 →
      weightedHeight f (σ*y) ≤ (1+y)/(1+b)*weightedHeight f (σ*b)) ∧
    (∀ x ∈ band, weightedHeight f x ≤ 1+|x|) := by
  -- Proposition 2.3, Step 3: C(z) = sqrt ((1+z)/(1-z)), Schwarz's lemma
  -- in disk coordinates centred at C(x₀) and g(x₀), then cancellation of
  -- the square-root weights. The two signs use opposite ordered pairs.
  obtain ⟨G, hd, hp, _, _, hr, _⟩ := cauchy_positive_response f
  have hcmp : ∀ x₀ x : ℝ, -1 < x₀ → x₀ ≤ x → x < 1 →
      (1-x)/(1-x₀)*weightedHeight f x₀ ≤ weightedHeight f x ∧
      weightedHeight f x ≤ (1+x)/(1+x₀)*weightedHeight f x₀ :=
    ProveEdges.slit_weighted_comparison G (g f) hd.differentiableOn hp hr
  have hz : weightedHeight f 0 = 1 := by simp [weightedHeight, prop1_centre f]
  exact ⟨hcmp, ProveEdges.edge_comparison_consequences (weightedHeight f) hz hcmp⟩

/-- Proposition 9.2, (9.7): contributions and the inner
limit at EACH tip separately. The finite sum retains every touch at that tip. -/
theorem touching_endpoint_masses (f : Flux) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    let touches := (levelRoots f s).filter (fun E => (P f).derivative.eval E = 0)
    (∀ E ∈ touches, s*(P f).derivative.derivative.eval E < 0) ∧
    (fold f {s}).toReal = ∑ E ∈ touches,
      (f.q:ℝ)/(4*Real.sqrt (|(P f).derivative.derivative.eval E/4|)) ∧
    Tendsto (weightedHeight f) (𝓝[band] s) (𝓝 (2*(fold f {s}).toReal)) ∧
    fold f {0} = 0 ∧ (∀ a : ℝ, a ≠ -1 → a ≠ 1 → fold f {a} = 0) := by
  -- Proposition 9.2, Steps 1–2: the indented upper-energy contour,
  -- the interior/simple-edge/touch residues, and Rolle's inward curvature.
  -- Step 3: coarea, reciprocal substitution, then dominated convergence
  -- of the exterior height kernel identify each tip mass separately.
  classical
  dsimp only
  have hm := ProveEdges.endpoint_masses_from_contour_balance f
    (ProveEdges.touching_contour_balance f)
  refine ⟨?_, ?_, hm.2.2 s hs, ?_, ?_⟩
  · intro E hE
    obtain ⟨hroot, hd⟩ := Finset.mem_filter.mp hE
    exact ProveEdges.touch_curvature_inward_rolle f s E hs
      ((mem_levelRoots_iff f s E).mp hroot) hd
  · rcases hs with rfl | rfl
    · exact hm.1
    · exact hm.2.1
  · exact ProveEdges.fold_no_other_atoms f 0 (by norm_num) (by norm_num)
  · exact fun a ha hb => ProveEdges.fold_no_other_atoms f a ha hb

def tiedBond (f : Flux) : ℝ := 2*Real.sin (Real.pi/(2*f.q))

/-- Proposition 9.5: every wrap interval, the pointwise bound, and strict
comparison with 4π/q, including q=1 and q=2. -/
theorem wrap_interval_bound (f : Flux) :
    (∀ γ₁ γ₂ : ℝ, 0 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ Real.pi →
      4*(∫ x in (Real.cos γ₂)..Real.cos γ₁, g f x) ≤
        2*f.q*tiedBond f*‖phase γ₂-phase γ₁‖) ∧
    (∀ x ∈ band, weightedHeight f x ≤ f.q*tiedBond f/2 ∧
      f.q*tiedBond f/2 ≤ Real.pi/2) ∧
    (spectralLength f).toReal ≤ 8*Real.sin (Real.pi/(2*f.q)) ∧
    8*Real.sin (Real.pi/(2*f.q)) < 4*Real.pi/f.q := by
  -- Proposition 9.5: tie the wraps, fix Y=-exp(iπ/q), and move the wrap
  -- to its bond of length 2 sin(π/(2q)) by diagonal site rephasing.
  -- Weyl monotonicity to the common upper matrix, with the positive and
  -- negative rank-one parts of the changed bond, bounds summed motion.
  -- Constant branch directions identify that motion with the window
  -- integral. Finally differentiate the interval bound and take [0,π].
  have hwrap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi →
      4*(∫ x in (Real.cos b)..Real.cos a, g f x) ≤
        2*f.q*tiedBond f*‖phase b-phase a‖ := by
    intro a b ha hab hb
    by_cases hq : f.q = 1
    · simpa only [tiedBond] using
        ProveEdges.wrap_interval_one f hq (ProveEdges.period_one_density f hq) a b
    · simpa only [tiedBond] using ProveEdges.wrap_interval_motion f
        (by have := f.q_pos; omega) a b ha hab.le hb
  have hH : 0 ≤ tiedBond f := by
    rw [tiedBond, ← ProveEdges.first_bond_norm]
    exact norm_nonneg _
  have hw := ProveEdges.weighted_bound_of_wrap f (tiedBond f) hH hwrap
  have hs := ProveEdges.tied_sine_bounds f
  refine ⟨hwrap, ?_, ?_, hs.2⟩
  · intro x hx
    exact ⟨hw x hx, hs.1⟩
  · have hh := ProveEdges.spectral_length_of_wrap f (tiedBond f) hwrap
    calc
      _ ≤ 4*tiedBond f := hh
      _ = _ := by unfold tiedBond; ring

/-- Corollary 9.6(ii): no touching on any side bounded above by M. -/
theorem no_touch_on_lower_side (f : Flux) (s : ℝ) (hs : s = -1 ∨ s = 1)
    (hupper : ∀ x : ℝ, 0 < x → x < 1 → g f (s*x) ≤ M (s*x)) :
    ∀ E : ℝ, (P f).eval E = 4*s → (P f).derivative.eval E ≠ 0 := by
  -- Corollary 9.6(ii): the logarithmic reference tips have zero weighted
  -- limit, whereas Proposition 9.2 gives a positive mass for every touch.
  classical
  have : NeBot (𝓝[band] s) := by
    rcases hs with rfl | rfl
    · rw [band, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ) < 1)]
      infer_instance
    · rw [band, nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ) < 1)]
      infer_instance
  have hdom : ∀ᶠ x in 𝓝[band] s, g f x ≤ M x := by
    rcases hs with rfl | rfl
    · filter_upwards [self_mem_nhdsWithin,
        (show Iio (0:ℝ) ∈ 𝓝[band] (-1:ℝ) from
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1:ℝ) < 0)))]
        with x hx hx0
      change x < 0 at hx0
      simpa using hupper (-x) (by linarith) (by linarith [hx.1])
    · filter_upwards [self_mem_nhdsWithin,
        (show Ioi (0:ℝ) ∈ 𝓝[band] (1:ℝ) from
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)))]
        with x hx hx0
      simpa using hupper x hx0 hx.2
  have href : Tendsto (fun x => Real.sqrt (1-x^2)*M x)
      (𝓝[band] s) (𝓝 (0:ℝ)) := by
    rcases hs with rfl | rfl
    · exact reference_basic_facts.2.2.2.2.2.mono_left
        (nhdsWithin_mono _ (fun x hx => hx.1))
    · exact reference_basic_facts.2.2.2.2.1.mono_left
        (nhdsWithin_mono _ (fun x hx => hx.2))
  have hz : Tendsto (weightedHeight f) (𝓝[band] s) (𝓝 (0:ℝ)) :=
    squeeze_zero' (Eventually.of_forall (fun x =>
      mul_nonneg (Real.sqrt_nonneg _) (density_nonnegative f x)))
      (hdom.mono (fun x hx => mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))) href
  obtain ⟨hcur, hmass, hlimit, _, _⟩ := touching_endpoint_masses f s hs
  have hzero : (fold f {s}).toReal = 0 := by
    have := tendsto_nhds_unique hlimit hz
    linarith
  intro E hE hd
  have hmem : E ∈ (levelRoots f s).filter
      (fun E => (P f).derivative.eval E = 0) :=
    Finset.mem_filter.mpr ⟨(mem_levelRoots_iff f s E).mpr hE, hd⟩
  have hc := hcur E hmem
  have hdd : (P f).derivative.derivative.eval E ≠ 0 := by
    intro he
    simp [he] at hc
  have hpos : 0 < (f.q:ℝ)/(4*Real.sqrt (|(P f).derivative.derivative.eval E/4|)) :=
    div_pos (by exact_mod_cast f.q_pos)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (abs_pos.mpr (div_ne_zero hdd (by norm_num)))))
  have hle := Finset.single_le_sum
    (f := fun E : ℝ => (f.q:ℝ)/(4*Real.sqrt (|(P f).derivative.derivative.eval E/4|)))
    (fun E _ => by positivity) hmem
  rw [← hmass, hzero] at hle
  linarith

/-- Corollary 9.6(ii), the equivalent unnumbered real-branch assertion:
both branches meeting at an arbitrary touch have a positive inverse-square-root
coefficient. The normalized slopes use s=P/4; multiplication by q/4 gives
the two root-weight coefficients in g. -/
theorem touch_inverse_slope_limits (f : Flux) (s E : ℝ) (hs : s = -1 ∨ s = 1)
    (hlevel : (P f).eval E = 4*s) (hder : (P f).derivative.eval E = 0) :
    ∃ em ep : ℝ → ℝ,
      Tendsto em (𝓝[band] s) (𝓝 E) ∧ Tendsto ep (𝓝[band] s) (𝓝 E) ∧
      (∀ᶠ x : ℝ in 𝓝[band] s, em x < E ∧ E < ep x ∧
        (P f).eval (em x) = 4*x ∧ (P f).eval (ep x) = 4*x) ∧
      0 < (Real.sqrt (2*|(P f).derivative.derivative.eval E/4|))⁻¹ ∧
      Tendsto (fun x => Real.sqrt (1-|x|)/|(P f).derivative.eval (em x)/4|)
        (𝓝[band] s) (𝓝 (Real.sqrt (2*|(P f).derivative.derivative.eval E/4|))⁻¹) ∧
      Tendsto (fun x => Real.sqrt (1-|x|)/|(P f).derivative.eval (ep x)/4|)
        (𝓝[band] s) (𝓝 (Real.sqrt (2*|(P f).derivative.derivative.eval E/4|))⁻¹) ∧
      Tendsto (fun x => Real.sqrt (1-|x|)*rootWeight f (em x))
        (𝓝[band] s) (𝓝 ((f.q:ℝ)/4*(Real.sqrt (2*|(P f).derivative.derivative.eval E/4|))⁻¹)) ∧
      Tendsto (fun x => Real.sqrt (1-|x|)*rootWeight f (ep x))
        (𝓝[band] s) (𝓝 ((f.q:ℝ)/4*(Real.sqrt (2*|(P f).derivative.derivative.eval E/4|))⁻¹)) := by
  obtain ⟨em,ep,hm,hp,hnear,hC,hml,hpl⟩ := EdgeSteps.real_touch_inverse_slopes
    (P f) s E hs hlevel hder (ProveEdges.touch_curvature_inward_rolle f s E hs hlevel hder)
  exact ⟨em,ep,hm,hp,hnear,hC,hml,hpl,
    EdgeSteps.rootWeight_inverse_slope_limit f em s _ hml,
    EdgeSteps.rootWeight_inverse_slope_limit f ep s _ hpl⟩

/-- Corollary 9.6(ii),(iii): all odd gaps open, the opposite even tip, and
the exact equality case in the elementary bandwidth bounds. -/
theorem edge_consequences (f : Flux) :
    (Odd f.q → ∀ s E : ℝ, (s = -1 ∨ s = 1) →
      (P f).eval E = 4*s → (P f).derivative.eval E ≠ 0) ∧
    (Even f.q → ∀ E : ℝ, (P f).eval E = -4*chi f → (P f).derivative.eval E ≠ 0) ∧
    8 ≤ bandwidth f ∧ bandwidth f < 4*Real.pi ∧
    (bandwidth f = 8 ↔ f.q = 1) := by
  -- Corollary 9.6(ii): apply the lower-side obstruction with precisely the
  -- half-sides given by Theorem 1.3's finite-period parity comparison.
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hq s E hs hE
    exact no_touch_on_lower_side f s hs (ProveEdges.odd_lower_side f hq s hs) E hE
  · intro hq E hE
    have hs : -chi f = -1 ∨ -chi f = 1 := by
      rcases chi_even_values f hq with h | h <;> simp [h]
    apply no_touch_on_lower_side f (-chi f) hs (ProveEdges.even_lower_side f hq) E
    linarith
  -- Corollary 9.6(iii): Lemma 2.2(iii) is strict for q > 1 and gives
  -- equality for q = 1; Proposition 9.5 supplies the strict upper bound.
  · by_cases hq : f.q = 1
    · exact ((cut_path_strict f).2.1 hq).2.ge
    · exact ((cut_path_strict f).1 (by have := f.q_pos; omega)).2.le
  · have hwrap := wrap_interval_bound f
    have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
    have h := mul_le_mul_of_nonneg_left hwrap.2.2.1 hq.le
    have hu := (lt_div_iff₀ hq).mp hwrap.2.2.2
    dsimp [bandwidth]
    nlinarith
  · constructor
    · intro heq
      by_contra hq
      have := ((cut_path_strict f).1 (by have := f.q_pos; omega)).2
      linarith
    · intro hq
      exact ((cut_path_strict f).2.1 hq).2

/-- Appendix A, proof of Corollary A.1: resolvent composition off the spectrum. -/
theorem site_resolvent_composition (f : Flux) (E : ℂ)
    (hE : ¬ ∃ e ∈ fullSpectrum f, E = (e:ℂ)) :
    harperSiteGreen f E =
      ((P f).derivative.eval₂ (algebraMap ℝ ℂ) E/(f.q:ℂ))*
        squareSiteGreen ((P f).eval₂ (algebraMap ℝ ℂ) E) := by
  -- Appendix A.1 Step 3: normalized block spectral trace, the logarithmic
  -- derivative of Chambers' determinant, and the independent wrap average.
  exact ProveSiteRes.magnetic_green_composition f E hE

/-- Appendix A: the special central boundary values are excluded from A.1(ii). -/
theorem site_centre_real_parts (f : Flux) :
    (∀ y : ℝ, 0 < y → (squareSiteGreen (Complex.I*y)).re = 0) ∧
    (∀ E : ℝ, (P f).eval E = 0 →
      Tendsto (fun y : ℝ => (harperSiteGreen f ((E:ℂ)+Complex.I*y)).re)
        (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  -- Appendix A.1, Step 3, final paragraph: symmetry makes G_square(iy)
  -- imaginary. At a root of P, factor the two polynomial remainders and
  -- apply the atomless dominated-convergence estimate to the resolvent
  -- identity, then use the off-spectrum composition formula.
  exact ⟨fun y _ => ProveSiteRes.square_green_centre_real y,
    fun E hE => ProveSiteRes.harper_central_real_limit f E hE (site_resolvent_composition f)⟩

/-- Appendix A: site-density edge limits and the half-value vertical boundary readout. -/
theorem site_density_edges :
    Tendsto squareSiteDensity (𝓝[<] (4:ℝ)) (𝓝 (1/(4*Real.pi))) ∧
    Tendsto squareSiteDensity (𝓝[>] (-4:ℝ)) (𝓝 (1/(4*Real.pi))) ∧
    (∀ s : ℝ, (s = -4 ∨ s = 4) →
      Tendsto (fun y : ℝ => -(squareSiteGreen ((s:ℂ)+Complex.I*y)).im/Real.pi)
        (𝓝[>] (0:ℝ)) (𝓝 (1/(8*Real.pi)))) := by
  -- Appendix A.1, the paragraph after (A.1): K(0)=π/2 gives the
  -- interior density; the vertical Poisson readout averages the interior
  -- and exterior limits. The helper controls the integrable density tail.
  refine ⟨?_, ?_, ProveSiteRes.vertical_edge_poisson⟩
  · simpa only [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-4:ℝ)<4)] using
      ProveSiteRes.density_interior_edge 4 (by norm_num)
  · simpa only [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-4:ℝ)<4)] using
      ProveSiteRes.density_interior_edge (-4) (by norm_num)

/-- Appendix A, after (A.1): logarithmic centre singularity of the site
density (the value assigned at the single point t=0 is immaterial). -/
theorem site_density_centre :
    Tendsto squareSiteDensity (𝓝[≠] (0:ℝ)) atTop ∧
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
      ∀ t : ℝ, 0 < |t| → |t| < ε →
        c*Real.log (1/|t|) ≤ squareSiteDensity t ∧
        squareSiteDensity t ≤ C*Real.log (1/|t|) := by
  -- Appendix A.1, the paragraph following (A.1): the complementary-modulus
  -- elliptic integral has a logarithmic endpoint singularity. The helper
  -- proves both reciprocal-integrand estimates and takes the punctured limit.
  exact ⟨ProveSiteRes.density_centre_limit, ProveSiteRes.density_log_bounds⟩

end Preprint
end HarperSquare


