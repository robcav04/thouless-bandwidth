import HarperSquare.TransferSteps.HalfHermitian
import HarperSquare.TransferSteps.HalfCircuit
import HarperSquare.TransferSteps.DirectCount
import HarperSquare.TransferSteps.GeometricCoefficient
import HarperSquare.ProveSite.CutCalibration
import HarperSquare.TransferSteps.HalfAngle
import HarperSquare.Reduction
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RealDeriv
import HarperSquare.ExampleProofs.Quadrants
import HarperSquare.ExampleProofs.Algebra
import HarperSquare.ExampleProofs.LayerAssembly
import Mathlib.Analysis.Real.Pi.Bounds
import HarperSquare.ExampleProofs.SineIntegral
import HarperSquare.ExampleProofs.Laurent
import HarperSquare.ExampleProofs.Pauli
import HarperSquare.ExampleProofs.PhysicalPauli
import HarperSquare.ExampleProofs.Lift
import HarperSquare.EnergyAlgebra
import Mathlib.Logic.Equiv.Fin.Rotate
import HarperSquare.ExampleProofs.Poisson
import HarperSquare.ExampleProofs.Binomial
import HarperSquare.ExampleProofs.Meromorphic
import HarperSquare.PoissonSteps.PhysicalHalfScalar
import HarperSquare.PoissonSteps.ZeroCotangent
import HarperSquare.ExampleProofs.ODE
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

def halfFlux : Flux := ⟨1,2,by decide,by decide,by decide⟩
def thirdFlux : Flux := ⟨1,3,by decide,by decide,by decide⟩
def halfHeight (x : ℝ) : ℝ := (Real.sqrt (1+x))⁻¹
def halfClock (k x : ℝ) : ℝ := (Real.sqrt (1+x*Real.cos k-x^2*Real.sin k^2/4))⁻¹
def oneSiteTime (x ψ : ℝ) : ℝ := ∫ s in (0:ℝ)..ψ, (delta x s)⁻¹
def oneSiteAngle (x v : ℝ) : ℝ := Function.invFun (oneSiteTime x) v
def jacobiDn (x v : ℝ) : ℝ := delta x (oneSiteAngle x v)
def realCs (x v : ℝ) : ℝ := Real.cos (oneSiteAngle x v)/Real.sin (oneSiteAngle x v)
def halfA (x ψ : ℝ) : ℝ := delta x ψ / Real.sqrt (1+x)
def halfTimeA (x v : ℝ) : ℝ := jacobiDn x v / Real.sqrt (1+x)
def halfFoldContinuous (lam : ℝ) : ℝ := if 0 < lam ∧ lam < 1 then
  Real.sqrt lam / (Real.pi*(1+lam)*Real.sqrt (1-lam)) else 0
def halfLayerBinomial (d : ℕ) (ell : ℤ) : ℕ :=
  if 0 ≤ (d:ℤ)+ell ∧ (d:ℤ)+ell ≤ 2*d ∧ Even ((d:ℤ)+ell) then
    (Nat.choose d (((d:ℤ)+ell)/2).toNat)^2 else 0

theorem prop5a_polynomial : P halfFlux = Polynomial.X^2 - Polynomial.C 4 := by
  have hc : chord halfFlux 1 = 2 := by
    simpa [halfFlux] using prop1_chord_product halfFlux
  apply Polynomial.funext
  intro E
  rw [P, Matrix.eval_charpoly]
  unfold halfFlux at hc ⊢
  rw [Matrix.det_fin_two]
  norm_num [openPath, Matrix.scalar_apply, Matrix.diagonal_apply, hc]
  <;> ring
theorem prop5a_path : levelRoots halfFlux 0 = {(-2:ℝ),2} ∧
      rootWeight halfFlux (-2) = 1/2 ∧ rootWeight halfFlux 2 = 1/2 := by
  constructor
  · ext e
    rw [mem_levelRoots_iff, prop5a_polynomial]
    simp only [eval_sub, eval_pow, eval_X, eval_C, mul_zero,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have : (e + 2) * (e - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  · simp only [rootWeight, prop5a_polynomial, show halfFlux.q=2 from rfl]
    norm_num
theorem prop5a_density (x : ℝ) (hx : -1 < x) : g halfFlux x = halfHeight x := by
  have hs : 0 < Real.sqrt (1+x) := Real.sqrt_pos.mpr (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ 1+x by linarith)
  have hroots : levelRoots halfFlux x = {-2*Real.sqrt (1+x),2*Real.sqrt (1+x)} := by
    ext e
    rw [mem_levelRoots_iff, prop5a_polynomial]
    simp only [eval_sub, eval_pow, eval_X, eval_C,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have hh : e^2 = (2*Real.sqrt (1+x))^2 := by nlinarith
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hh with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl) <;> nlinarith
  have hne : -2*Real.sqrt (1+x) ≠ 2*Real.sqrt (1+x) := by linarith
  have hp (e : ℝ) : (P halfFlux).derivative.eval e = 2*e := by
    norm_num [prop5a_polynomial]
  unfold g
  rw [hroots]
  simp only [Finset.sum_insert, Finset.mem_singleton, hne, not_false_eq_true,
    Finset.sum_singleton]
  simp only [rootWeight, hp, show halfFlux.q=2 from rfl]
  norm_num [halfHeight, abs_mul, abs_of_pos hs, abs_of_nonneg hs.le]
  <;> field_simp [hs.ne'] <;> ring
theorem prop5a_below (x : ℝ) (hx : x < -1) : g halfFlux x = 0 := by
  have he : levelRoots halfFlux x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    rw [mem_levelRoots_iff, prop5a_polynomial] at he
    simp only [eval_sub, eval_pow, eval_X, eval_C] at he
    nlinarith [sq_nonneg e]
  simp [g, he]
theorem prop5a_energies (x : ℝ) (hx : -1 < x) :
    levelRoots halfFlux x = {-2*Real.sqrt (1+x),2*Real.sqrt (1+x)} := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+x by linarith)
  ext e
  rw [mem_levelRoots_iff, prop5a_polynomial]
  simp only [eval_sub, eval_pow, eval_X, eval_C,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    have hh : e^2 = (2*Real.sqrt (1+x))^2 := by nlinarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hh with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> nlinarith

/-- Proposition 4.2 touching-side explanation: at x=-1 the two roots coincide. -/
theorem prop5a_touching_roots : levelRoots halfFlux (-1) = {0} := by
  ext e
  rw [mem_levelRoots_iff, prop5a_polynomial]
  simp only [eval_sub, eval_pow, eval_X, eval_C, Finset.mem_singleton]
  constructor
  · intro h
    nlinarith [sq_nonneg e]
  · rintro rfl
    norm_num

/-- Half-flux spectral-set calculation used in Example 9.3. -/
theorem prop5a_closed_band_energies (x : ℝ) (hx : |x| ≤ 1) :
    -2*Real.sqrt (1+x) ∈ fullSpectrum halfFlux ∧
      2*Real.sqrt (1+x) ∈ fullSpectrum halfFlux := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+x by have := (abs_le.mp hx).1; linarith)
  simp only [prop1_spectrum, Set.mem_setOf_eq]
  constructor <;> change |(P halfFlux).eval _| ≤ 4
  all_goals
    rw [prop5a_polynomial]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    have he : (2*Real.sqrt (1+x))^2 - 4 = 4*x := by nlinarith
    have hn : (-2*Real.sqrt (1+x))^2 - 4 = 4*x := by nlinarith
    first | rw [he] | rw [hn]
    rw [abs_mul]
    norm_num
    linarith
theorem prop5a_quartic (k x : ℝ) (hx : x ∈ band) :
    (tiedTick halfFlux k (4*x)).charpoly = Polynomial.X^4 +
      Polynomial.C ((2*Real.cos k-x*Real.sin k^2 : ℝ) : ℂ)*Polynomial.X^2+1 := by
  -- Proposition 4.1 Step 2: Hermitian blocks, first-channel UV* gauge,
  -- squaring, Chambers, and determinant-one unitary coefficient symmetry.
  exact TransferSteps.half_hermitian_quartic prop5a_polynomial k x hx
theorem prop5a_cleared_trace (u z : ℂ) :
    D halfFlux u z = r u^2*(z^2+z⁻¹^2)+2*(u^2-u⁻¹^2) := by
  have hw : omega halfFlux = -1 :=
    (show IsPrimitiveRoot (omega halfFlux) 2 from omega_primitive halfFlux).eq_neg_one_of_two_right
  change (ordered (rowOver (omega halfFlux) u z (-1)) 2).trace = _
  rw [hw]
  exact ExampleProofs.two_row_trace u z

theorem prop5a_phase_derivative (u z : ℂ) (hz : z ≠ 0) :
    Dtheta halfFlux u z=2*Complex.I*r u^2*(z^2-z⁻¹^2) := by
  have he : D halfFlux u = fun w => r u^2*(w^2+w⁻¹^2)+2*(u^2-u⁻¹^2) :=
    funext (prop5a_cleared_trace u)
  have hd : HasDerivAt (D halfFlux u) (2*r u^2*(z-z⁻¹^3)) z := by
    rw [he]
    convert (((((hasDerivAt_id z).pow 2).add
      (((hasDerivAt_id z).inv hz).pow 2)).const_mul (r u^2)).add_const
      (2*(u^2-u⁻¹^2))) using 1
    · funext w
      rfl
    · simp only [Pi.inv_apply,id_eq]
      field_simp [hz]
      ring_nf
      field_simp [hz]
      <;> ring
  rw [Dtheta,hd.deriv]
  field_simp [hz]
  <;> ring

theorem prop5a_root_slope (k x : ℝ) (hx : x ∈ band) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ∈ tickRoots halfFlux k (4*x)) :
    |phaseSlope halfFlux k z| = |Real.sin k| * halfClock k x/16 := by
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; nlinarith [abs_lt.mpr hx]
  have hunit := ((prop6a_simple halfFlux k (4*x) hk ht).2 z hz).1
  have hz0 : z ≠ 0 := by intro h; simp [h] at hunit
  have hp : (tiedTick halfFlux k (4*x)).charpoly.eval z=0 := by
    have hm : z ∈ (tiedTick halfFlux k (4*x)).charpoly.roots := by
      simpa only [tickRoots,Multiset.mem_toFinset] using hz
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hm
  rw [prop5a_quartic k x hx] at hp
  norm_num only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] at hp
  have hsum : z^2+z⁻¹^2 = -((2*Real.cos k-x*Real.sin k^2:ℝ):ℂ) := by
    field_simp [hz0]
    linear_combination hp
  have hzi : z⁻¹^2=conj (z^2) := by rw [Complex.inv_eq_conj hunit]; simp
  have ha : (z^2).re=x*Real.sin k^2/2-Real.cos k := by
    have hh := congrArg Complex.re hsum
    rw [hzi] at hh
    simp only [Complex.add_re,Complex.conj_re,Complex.neg_re,Complex.ofReal_re] at hh
    linarith
  let ρ : ℝ := 2/Real.sin k
  have hr : r (rapidity k)=(ρ:ℂ) := by
    simpa only [r,ρ,Complex.ofReal_add,Complex.ofReal_inv,
      Complex.ofReal_div,Complex.ofReal_ofNat] using
      congrArg Complex.ofReal (ExampleProofs.rapidity_algebra k hk).1
  have hδ : 0 < 1+x*Real.cos k-x^2*Real.sin k^2/4 :=
    ExampleProofs.clock_positive k x (abs_lt.mpr hx)
  have hδn : Real.sqrt (1+x*Real.cos k-x^2*Real.sin k^2/4) ≠ 0 :=
    (Real.sqrt_pos.mpr hδ).ne'
  have hs : Real.sqrt (1-(x*Real.sin k^2/2-Real.cos k)^2) =
      |Real.sin k| * Real.sqrt (1+x*Real.cos k-x^2*Real.sin k^2/4) := by
    have he : 1-(x*Real.sin k^2/2-Real.cos k)^2 =
        Real.sin k^2*(1+x*Real.cos k-x^2*Real.sin k^2/4) := by
      nlinarith [Real.sin_sq_add_cos_sq k]
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [phaseSlope,one_div,prop5a_phase_derivative _ z hz0,hr,
    ExampleProofs.unit_square_slope z hunit _ ρ ha,hs]
  dsimp [ρ,halfClock]
  field_simp [hk,abs_ne_zero.mpr hk,hδn]
  rw [sq_abs]
  ring

theorem prop5a_running_clock (k x : ℝ) (hx : x ∈ band) (hk : Real.sin k ≠ 0) :
    runningR halfFlux k (4*x)=halfClock k x := by
  classical
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; nlinarith [abs_lt.mpr hx]
  have hc := (prop6a_simple halfFlux k (4*x) hk ht).1
  have hs : (∑ z ∈ tickRoots halfFlux k (4*x), |phaseSlope halfFlux k z|) =
      (tickRoots halfFlux k (4*x)).card*(|Real.sin k| * halfClock k x/16) := by
    calc
      _ = ∑ z ∈ tickRoots halfFlux k (4*x), |Real.sin k| * halfClock k x/16 := by
        apply Finset.sum_congr rfl
        intro z hz
        exact prop5a_root_slope k x hx hk z hz
      _ = _ := by simp
  rw [runningR,hs,hc]
  norm_num only [show halfFlux.q=2 from rfl,Nat.cast_ofNat]
  field_simp [abs_ne_zero.mpr hk]
  ring

theorem prop5a (k x : ℝ) (hx : x ∈ band) : R halfFlux k (4*x) = halfClock k x := by 
  by_cases hk : Real.sin k=0
  · rw [R,if_pos hk]
    have hc : Real.cos k ≠ 0 := by
      intro h
      have hh := Real.sin_sq_add_cos_sq k
      simp [hk,h] at hh
    have he : ∀ᶠ a in 𝓝[≠] k, Real.sin a ≠ 0 :=
      (Real.hasDerivAt_sin k).eventually_ne hc
    have hδn : Real.sqrt (1+x*Real.cos k-x^2*Real.sin k^2/4) ≠ 0 :=
      (Real.sqrt_pos.mpr (ExampleProofs.clock_positive k x (abs_lt.mpr hx))).ne'
    have hrad : ContinuousAt (fun a : ℝ => 1+x*Real.cos a-x^2*Real.sin a^2/4) k := by
      fun_prop
    have hh : ContinuousAt (fun a => halfClock a x) k :=
      (Real.continuous_sqrt.continuousAt.comp hrad).inv₀ hδn
    have hl := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {k}ᶜ))
    have hEq : (fun a => runningR halfFlux a (4*x)) =ᶠ[𝓝[≠] k]
        (fun a => halfClock a x) := he.mono fun a ha => prop5a_running_clock a x hx ha
    exact (hl.congr' hEq.symm).limUnder_eq
  · rw [R,if_neg hk]
    exact prop5a_running_clock k x hx hk

/-- Proposition 4.2: the lifted tangent substitution gives dv=dψ/Δ. -/
theorem prop5b_time_element (x ψ : ℝ) (hx : x ∈ band) :
    R halfFlux (2*ExampleProofs.scaledAngle (Real.sqrt (1+x)) ψ) (4*x)/2 *
      (2*Real.sqrt (1+x)/(1+x*Real.sin ψ^2)) = (delta x ψ)⁻¹ := by
  let a := Real.sqrt (1+x)
  let L := ExampleProofs.scaledAngle a ψ
  let Q := 1+x*Real.sin ψ^2
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hx.1])
  have ha2 : a^2=1+x := Real.sq_sqrt (by linarith [hx.1])
  have hQ : Real.cos ψ^2+a^2*Real.sin ψ^2=Q := by
    dsimp [Q]
    rw [ha2]
    nlinarith [Real.sin_sq_add_cos_sq ψ]
  have hQp : 0 < Q := by
    rw [← hQ]
    simpa using ExampleProofs.trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)
  have hsin := (ExampleProofs.scaledAngle_sin_cos a ψ ha).2
  have hcos := (ExampleProofs.scaledAngle_sin_cos a ψ ha).1
  rw [hQ] at hsin hcos
  have hδ := ExampleProofs.delta_positive x (abs_lt.mpr hx) ψ
  have hδ2 : delta x ψ^2=1-x^2*Real.sin ψ^2 := Real.sq_sqrt (Real.sqrt_pos.mp hδ).le
  have hsQ : Real.sqrt Q^2=Q := Real.sq_sqrt hQp.le
  have hsk : Real.sin (2*L)=2*a*Real.sin ψ*Real.cos ψ/Q := by
    calc
      _ = 2*(a*Real.sin ψ/Real.sqrt Q)*(Real.cos ψ/Real.sqrt Q) := by
        rw [Real.sin_two_mul,hsin,hcos]
      _ = (2*a*Real.sin ψ*Real.cos ψ)/(Real.sqrt Q)^2 := by ring
      _ = _ := by rw [hsQ]
  have hck : Real.cos (2*L)=(Real.cos ψ^2-a^2*Real.sin ψ^2)/Q := by
    rw [Real.cos_two_mul,hcos]
    simp only [div_pow,hsQ]
    field_simp [hQp.ne']
    rw [← hQ]
    ring
  have he : 1+x*Real.cos (2*L)-x^2*Real.sin (2*L)^2/4 = (a*delta x ψ/Q)^2 := by
    rw [hsk,hck]
    simp only [div_pow,mul_pow]
    rw [hδ2,ha2]
    field_simp [hQp.ne']
    dsimp [Q]
    rw [show Real.cos ψ^2=1-Real.sin ψ^2 by nlinarith [Real.sin_sq_add_cos_sq ψ]]
    ring
  rw [prop5a _ x hx]
  change (Real.sqrt (1+x*Real.cos (2*L)-x^2*Real.sin (2*L)^2/4))⁻¹/2*
    (2*a/Q)=(delta x ψ)⁻¹
  rw [he,Real.sqrt_sq (div_nonneg (mul_nonneg ha.le hδ.le) hQp.le)]
  field_simp [ha.ne',hδ.ne',hQp.ne']
  <;> ring

/-- Each increasing phase branch spends R dk/2, and needs two momentum
turns to return to itself. This is the time of that complete circuit. -/
theorem prop5b_period (x : ℝ) (hx : x ∈ band) :
    (∫ k in (0:ℝ)..4*Real.pi, R halfFlux k (4*x)/2) = squarePeriod x := by 
  let a := Real.sqrt (1+x)
  let f : ℝ → ℝ := fun ψ => 2*ExampleProofs.scaledAngle a ψ
  let f' : ℝ → ℝ := fun ψ => 2*a/(1+x*Real.sin ψ^2)
  let g : ℝ → ℝ := fun k => R halfFlux k (4*x)/2
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hx.1])
  have ha2 : a^2=1+x := Real.sq_sqrt (by linarith [hx.1])
  have hQ (ψ : ℝ) : Real.cos ψ^2+a^2*Real.sin ψ^2=1+x*Real.sin ψ^2 := by
    rw [ha2]
    nlinarith [Real.sin_sq_add_cos_sq ψ]
  have hder (ψ : ℝ) : HasDerivAt f (f' ψ) ψ := by
    have hh := (ExampleProofs.scaledAngle_deriv a ψ ha).const_mul 2
    rw [hQ] at hh
    convert hh using 1 <;> dsimp [f,f'] <;> ring
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun ψ => (hder ψ).continuousAt
  have hnonneg (ψ : ℝ) (_ : ψ ∈ Ioo (min 0 (2*Real.pi)) (max 0 (2*Real.pi))) :
      0 ≤ f' ψ := by
    dsimp [f']
    have hp := ExampleProofs.trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)
    rw [one_mul,hQ] at hp
    positivity
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hcont.continuousOn (fun ψ _ => hder ψ) hnonneg
  have hf0 : f 0=0 := by simp [f,ExampleProofs.scaledAngle_zero]
  have hfp : f (2*Real.pi)=4*Real.pi := by
    have hh := ExampleProofs.scaledAngle_add_pi a Real.pi
    rw [ExampleProofs.scaledAngle_pi] at hh
    dsimp [f]
    rw [show 2*Real.pi=Real.pi+Real.pi by ring,hh]
    ring
  rw [hf0,hfp] at hs
  have he : (fun ψ => (g ∘ f) ψ*f' ψ)=(fun ψ => (delta x ψ)⁻¹) := by
    funext ψ
    exact prop5b_time_element x ψ hx
  rw [he] at hs
  exact hs.symm.trans (ExampleProofs.elliptic_quadrants x (abs_lt.mpr hx)).2

theorem prop5b_visits (x : ℝ) (hx : x ∈ band) :
    oneSiteTime x (Real.pi/2) = K x ∧ oneSiteTime x Real.pi = 2*K x ∧
      oneSiteTime x (2*Real.pi) = 4*K x := by
  have hh := ExampleProofs.elliptic_quadrants x (abs_lt.mpr hx)
  exact ⟨rfl, hh⟩

/-- Proposition 4.2: the global tangent lift and its full stop itinerary. -/
theorem prop5b_lifted_tangent (x : ℝ) (hx : x ∈ band) :
    let k : ℝ → ℝ := fun ψ => 2*ExampleProofs.scaledAngle (Real.sqrt (1+x)) ψ
    Continuous k ∧ StrictMono k ∧
      (∀ ψ, Real.tan (k ψ/2)=Real.sqrt (1+x)*Real.tan ψ) ∧
      (∀ ψ, k (ψ+Real.pi)=k ψ+2*Real.pi) := by
  let a := Real.sqrt (1+x)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [hx.1])
  have hc : Continuous (ExampleProofs.scaledAngle a) :=
    continuous_iff_continuousAt.mpr fun ψ => (ExampleProofs.scaledAngle_deriv a ψ ha).continuousAt
  refine ⟨continuous_const.mul hc,?_,?_,?_⟩
  · intro u v huv
    have hh := ExampleProofs.scaledAngle_strictMono a ha huv
    dsimp
    linarith
  · intro ψ
    dsimp
    rw [show 2*ExampleProofs.scaledAngle a ψ/2=ExampleProofs.scaledAngle a ψ by ring]
    exact ExampleProofs.scaledAngle_tan a ψ ha
  · intro ψ
    dsimp
    rw [ExampleProofs.scaledAngle_add_pi]
    ring

theorem prop5b_time_shift (x ψ : ℝ) (hx : x ∈ band) :
    oneSiteTime x (ψ+Real.pi)=oneSiteTime x ψ+2*K x := by
  let h : ℝ → ℝ := fun s => (delta x s)⁻¹
  have hi (u v : ℝ) : IntervalIntegrable h volume u v :=
    (elliptic_integrand_continuous x (abs_lt.mpr hx)).intervalIntegrable u v
  have hp : Function.Periodic h Real.pi := by intro s; simp [h,delta,Real.sin_add_pi]
  have hh := hp.intervalIntegral_add_eq_add 0 ψ hi
  simp only [zero_add] at hh
  have hq := (ExampleProofs.elliptic_quadrants x (abs_lt.mpr hx)).1
  change (∫ s in (0:ℝ)..Real.pi, h s)=2*K x at hq
  rw [hq] at hh
  change (∫ s in (0:ℝ)..ψ+Real.pi, h s)=(∫ s in (0:ℝ)..ψ, h s)+2*K x
  simpa only [zero_add] using hh

theorem prop5b_stop_schedule (x : ℝ) (hx : x ∈ band) :
    let k : ℝ → ℝ := fun ψ => 2*ExampleProofs.scaledAngle (Real.sqrt (1+x)) ψ
    (k 0,oneSiteTime x 0)=(0,0) ∧
    (k (Real.pi/2),oneSiteTime x (Real.pi/2))=(Real.pi,K x) ∧
    (k Real.pi,oneSiteTime x Real.pi)=(2*Real.pi,2*K x) ∧
    (k (3*Real.pi/2),oneSiteTime x (3*Real.pi/2))=(3*Real.pi,3*K x) ∧
    (k (2*Real.pi),oneSiteTime x (2*Real.pi))=(4*Real.pi,4*K x) := by
  have hv := prop5b_visits x hx
  have hT3 : oneSiteTime x (3*Real.pi/2)=3*K x := by
    rw [show 3*Real.pi/2=Real.pi/2+Real.pi by ring,prop5b_time_shift x _ hx,hv.1]
    ring
  have hk3 : 2*ExampleProofs.scaledAngle (Real.sqrt (1+x)) (3*Real.pi/2)=3*Real.pi := by
    rw [show 3*Real.pi/2=Real.pi/2+Real.pi by ring,ExampleProofs.scaledAngle_add_pi,
      ExampleProofs.scaledAngle_half_pi]
    ring
  have hk4 : 2*ExampleProofs.scaledAngle (Real.sqrt (1+x)) (2*Real.pi)=4*Real.pi := by
    rw [show 2*Real.pi=Real.pi+Real.pi by ring,ExampleProofs.scaledAngle_add_pi,
      ExampleProofs.scaledAngle_pi]
    ring
  dsimp only
  simp only [ExampleProofs.scaledAngle_zero,ExampleProofs.scaledAngle_half_pi,
    ExampleProofs.scaledAngle_pi,hk3,hk4,hT3,hv.1,hv.2.1,hv.2.2]
  simp [oneSiteTime]
  ring

/-- Proposition 4.1 Step 2: convert 2 cos(2θ)+C=0 to the phase quartic,
using z=exp(iθ) and z²+z⁻²=2 cos(2θ). -/
theorem prop5b_phase_quartic (θ C : ℝ) (hθ : 2*Real.cos (2*θ)+C=0) :
    (phase θ)^4+(C:ℂ)*(phase θ)^2+1=0 := by
  have hz : phase θ≠0 := Complex.exp_ne_zero _
  have hpair : phase θ^2+(phase θ)⁻¹^2=(2*Real.cos (2*θ):ℝ) := by
    have he : phase θ^2=phase (2*θ) := by rw [show 2*θ=θ+θ by ring,phase_add]; ring
    have hi : (phase θ)⁻¹^2=phase (-(2*θ)) := by
      rw [inv_pow,he]
      simp [phase,Complex.exp_neg]
    have hph (v : ℝ) : phase v=(Real.cos v:ℂ)+(Real.sin v:ℂ)*Complex.I := by
      rw [phase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    rw [he,hi,hph,hph]
    simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    push_cast
    ring
  have hh : phase θ^2+(phase θ)⁻¹^2+(C:ℂ)=0 := by
    rw [hpair,← Complex.ofReal_add,hθ,Complex.ofReal_zero]
  field_simp [hz] at hh
  linear_combination hh

/-- Proposition 4.1, last sentence: the two analytic positive Hamiltonian
branches have elapsed slope R/2, exchange after one turn and close after two. -/
theorem prop5b_analytic_circuit (x : ℝ) (hx : x∈band) :
    ∃ C : IncreasingBranches halfFlux (4*x),
      (∀ j k, C.speed j k=R halfFlux k (4*x)/2) ∧
      (∀ j, C.monodromy j≠j) ∧
      (∀ j k, C.z j (k+4*Real.pi)=C.z j k) := by
  -- Proposition 4.1 Step 3: continue the actual analytic stopped germs;
  -- no real part vanishes inside a turn, so first-order slope matching
  -- excludes a fixed sheet. The two sheets must therefore exchange.
  have ht : |4*x|<4 := by rw [abs_mul]; norm_num; linarith [abs_lt.mpr hx]
  obtain ⟨C⟩ := prop7_increasing_branches halfFlux (4*x) ht
  have hE (e : ℝ) (he : (P halfFlux).eval e=4*x) : e≠0 := by
    rw [prop5a_polynomial] at he
    norm_num only [eval_sub,eval_pow,eval_X,eval_C] at he
    intro hz; rw [hz] at he; nlinarith [hx.1]
  have hRe (j : Fin halfFlux.q) (k : ℝ) (hk : k∈Ioo 0 (2*Real.pi)) :
      (C.z j k).re≠0 := by
    have hr := C.root j k
    rw [prop5a_quartic k x hx] at hr
    norm_num only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] at hr
    exact TransferSteps.half_root_real_ne_zero x k (abs_lt.mpr hx) hk _ (C.unit j k) hr
  have hcir := TransferSteps.two_sheet_circuit halfFlux (4*x) rfl C hE hRe
  refine ⟨C,?_,hcir⟩
  intro j k
  have hrun (a : ℝ) (ha : Real.sin a≠0) : C.speed j a=R halfFlux a (4*x)/2 := by
    have hz : C.z j a∈tickRoots halfFlux a (4*x) := by
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using C.root j a
    have hmag := prop5a_root_slope a x hx ha _ hz
    rw [← prop5a a x hx] at hmag
    calc
      _ = |elapsedSlope halfFlux a (C.z j a)| := by
        rw [← C.running_speed j a ha,abs_of_pos (C.positive j a)]
      _ = _ := by
        rw [elapsedSlope,show (4*halfFlux.q:ℝ)=8 by norm_num [halfFlux]]
        rw [abs_mul,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<8),hmag]
        field_simp [abs_ne_zero.mpr ha]
        <;> ring
  have hR : Continuous (fun a => R halfFlux a (4*x)/2) := by
    simp_rw [prop5a _ x hx]
    unfold halfClock
    apply Continuous.div_const
    exact (by fun_prop : Continuous (fun a => Real.sqrt
      (1+x*Real.cos a-x^2*Real.sin a^2/4))).inv₀
        (fun a => (Real.sqrt_pos.mpr (ExampleProofs.clock_positive a x (abs_lt.mpr hx))).ne')
  have he : C.speed j=ᶠ[𝓝[≠] k] (fun a => R halfFlux a (4*x)/2) := by
    filter_upwards [StopProofs.running_punctured k] with a ha
    exact hrun a ha
  exact (StopProofs.continuous_germ_of_punctured _ _ k (C.analytic_speed j k).continuousAt
    hR.continuousAt he).self_of_nhds

theorem prop5b_cut_tick (k : ℝ) : reflectingTick halfFlux k = Matrix.of (fun i j =>
    match i.1, i.2.val, j.1, j.2.val with
    | false, 0, true, 0 => -Complex.I
    | false, 1, false, 0 => (Real.sin k : ℂ)
    | false, 1, true, 1 => -Complex.I*(Real.cos k : ℂ)
    | true, 0, false, 0 => -Complex.I*(Real.cos k : ℂ)
    | true, 0, true, 1 => (Real.sin k : ℂ)
    | true, 1, false, 1 => -Complex.I
    | _, _, _, _ => 0) := by
  have hw : omega halfFlux = -1 :=
    (show IsPrimitiveRoot (omega halfFlux) 2 from omega_primitive halfFlux).eq_neg_one_of_two_right
  have hcos : Real.cos k = Real.cos (k/2)^2-Real.sin (k/2)^2 := by
    have hh := Real.cos_two_mul (k/2)
    rw [show 2*(k/2)=k by ring] at hh
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  have hsin : Real.sin k = 2*Real.sin (k/2)*Real.cos (k/2) := by
    convert Real.sin_two_mul (k/2) using 1 <;> ring
  have hu : (Finset.univ : Finset (Fin halfFlux.q)) =
      {⟨0,by decide⟩,⟨1,by decide⟩} := by decide
  unfold halfFlux at hw hu ⊢
  ext ⟨i,j⟩ ⟨m,n⟩
  cases i <;> cases m <;> fin_cases j <;> fin_cases n <;>
    norm_num [reflectingTick, pulse, swap, cutEast, cutNorth, hw, hu, Matrix.of_apply,
      Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, hcos, hsin,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]

/-- Example 5.4: two cut ticks equal minus the exchange pulse through angle k. -/
theorem prop5b_two_ticks (k : ℝ) :
    (reflectingTick halfFlux k)^2 = -pulse halfFlux (cutEast halfFlux) (2*k) := by
  have hu : (Finset.univ : Finset (Fin halfFlux.q)) =
      {⟨0,by decide⟩,⟨1,by decide⟩} := by decide
  rw [prop5b_cut_tick]
  unfold halfFlux at hu ⊢
  rw [pow_two]
  ext ⟨i,j⟩ ⟨m,n⟩
  cases i <;> cases m <;> fin_cases j <;> fin_cases n <;>
    norm_num [pulse, swap, cutEast, hu, Matrix.of_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;> ring_nf <;> simp [Complex.I_sq]

/-- Example 5.4: each of the four running eigenvectors has probability 1/4 at every end. -/
theorem prop5b_four_probabilities (k : ℝ) (hk : Real.sin k ≠ 0)
    (ζ : ℂ) (hζ : ‖ζ‖=1) (v : EndVector halfFlux)
    (hv : (reflectingTick halfFlux k).mulVec v = ζ • v)
    (hn : ∑ j, ‖v j‖^2 = 1) : ∀ j, ‖v j‖^2 = 1/4 := by
  letI : NeZero halfFlux.q := ⟨by decide⟩
  have hu : (Finset.univ : Finset (Fin halfFlux.q)) = {0,1} := by decide
  have h01 : (0 : Fin halfFlux.q) ≠ 1 := by decide
  have hv0 : (0 : Fin halfFlux.q).val = 0 := by decide
  have hv1 : (1 : Fin halfFlux.q).val = 1 := by decide
  have hmod : (1:ℕ)%halfFlux.q=1 := by decide
  have hfirst : -Complex.I*v (true,0)=ζ*v (false,0) := by
    have hh := congrFun hv (false,0)
    rw [prop5b_cut_tick] at hh
    simpa [hu, h01, Ne.symm h01, hv0, hv1, hmod, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two] using hh
  have hlast : -Complex.I*v (false,1)=ζ*v (true,1) := by
    have hh := congrFun hv (true,1)
    rw [prop5b_cut_tick] at hh
    simpa [hu, h01, Ne.symm h01, hv0, hv1, hmod, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two] using hh
  have htwice : ((reflectingTick halfFlux k)^2).mulVec v = ζ^2 • v := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, pow_two]
  rw [prop5b_two_ticks] at htwice
  have ha := congrFun htwice (false,0)
  have hd := congrFun htwice (true,1)
  norm_num [pulse, swap, cutEast, hu, h01, Ne.symm h01, hv0, hv1, show halfFlux.q=2 from rfl, Matrix.one_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    -Complex.ofReal_cos, -Complex.ofReal_sin] at ha hd
  have hnorm : ‖v (false,0)‖^2+‖v (false,1)‖^2+
      ‖v (true,0)‖^2+‖v (true,1)‖^2=1 := by
    simpa [hu, h01, Ne.symm h01, Fintype.sum_prod_type, Fin.sum_univ_two,
      add_comm, add_left_comm, add_assoc] using hn
  obtain ⟨h0,h1,h2,h3⟩ := ExampleProofs.exchange_four_weights _ _ _ _ ζ
    (Real.cos k) (Real.sin k) hk hζ hfirst hlast
    (by linear_combination ha) (by linear_combination hd) hnorm
  rintro ⟨b,j⟩
  cases b <;> fin_cases j <;> assumption
theorem prop5b (x : ℝ) (hx : x ∈ band) : B halfFlux 0 (4*x) = (M x : ℂ) := by
  have ht : |4*x| < 4 := by
    rw [abs_mul]
    norm_num
    have := abs_lt.mpr hx
    linarith
  have hc : Continuous (fun k => R halfFlux k (4*x)) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    have hh : ContinuousAt (fun kt : ℝ × ℝ => R halfFlux kt.1 kt.2) (k,4*x) :=
      (prop7.analytic halfFlux k (4*x) ht).continuousAt
    have hp : ContinuousAt (fun y : ℝ => (y,4*x)) k :=
      continuousAt_id.prodMk continuousAt_const
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (y,4*x)) (x := k) hh hp
    exact hcomp
  have hp : Function.Periodic (fun k => R halfFlux k (4*x)) (2*Real.pi) :=
    fun k => prop7.periodic halfFlux k (4*x) ht
  have hi := hp.intervalIntegral_add_zsmul_eq 2 0 (fun a b => hc.intervalIntegrable a b)
  norm_num at hi
  rw [show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring] at hi
  have hperiod := prop5b_period x hx
  rw [intervalIntegral.integral_div, hi] at hperiod
  have he : (∫ k in (0:ℝ)..2*Real.pi, R halfFlux k (4*x)) = 4*K x := by
    dsimp [squarePeriod] at hperiod
    linarith
  simp only [B, Int.cast_zero, neg_zero, zero_mul, phase, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul]
  rw [intervalIntegral.integral_ofReal, he]
  push_cast
  dsimp [M]
  push_cast
  field_simp
  <;> ring
theorem prop5b_source (k : ℝ) : R halfFlux k 0 = 1 := by
  have hrun (k : ℝ) (hk : Real.sin k ≠ 0) : R halfFlux k 0 = 1 := by
    classical
    obtain ⟨E⟩ := ProveSite.calibrated_cut_basis halfFlux k hk
    have hp (ζ : ℂ) (hζ : ζ ∈ tickRoots halfFlux k 0) :
        endProbability halfFlux (E.mode ζ) = 1/4 := by
      have hnorm : ∑ j, ‖E.mode ζ j‖^2 = 1 := by
        have hh := congrArg Complex.re (E.orthonormal ζ hζ ζ hζ)
        simpa [dotProduct, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply] using hh
      have hh := prop5b_four_probabilities k hk ζ
        ((prop6a_simple halfFlux k 0 hk (by norm_num)).2 ζ hζ).1
        (E.mode ζ) (E.eigen ζ hζ) hnorm (drivenEndIndex halfFlux)
      simpa only [endProbability, drivenEnd_pairing] using hh
    rw [R, if_neg hk, runningR, Finset.mul_sum]
    calc
      _ = ∑ ζ ∈ tickRoots halfFlux k 0, (1/4:ℝ) := by
        apply Finset.sum_congr rfl
        intro ζ hζ
        have hcal := ProveSite.forward_calibration halfFlux k hk ζ (E.mode ζ)
          (E.eigen ζ hζ) (ProveSite.cut_basis_mode_norm halfFlux k E ζ hζ)
        rw [hcal.1, hcal.2, hp ζ hζ]
      _ = 1 := by
        simp [(prop6a_simple halfFlux k 0 hk (by norm_num)).1, show halfFlux.q=2 from rfl]
  by_cases hk : Real.sin k = 0
  · exact running_constant_at_stop halfFlux 0 1 hrun k hk
  · exact hrun k hk

/-- Proposition 4.3: the constant clock-phase average of the geometric resolvent. -/
theorem prop5c_constant_term_integral (k t : ℝ) (ht : |t|<4) :
    (2*Real.pi)⁻¹ * (∫ α in (0:ℝ)..2*Real.pi,
      (1-(t/16)*(2*Real.cos (2*α)-2*Real.cos k))⁻¹)=R halfFlux k t := by
  let x := t/4
  have hx : |x|<1 := by dsimp [x]; rw [abs_div]; norm_num; linarith
  have hxc : -|x|≤x*Real.cos k := by
    have hh : |x*Real.cos k|≤|x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k)
    exact (abs_le.mp hh).1
  let c := 1+x*Real.cos k/2-x/2
  let d := 1+x*Real.cos k/2+x/2
  have hc : 0<c := by dsimp [c]; linarith [le_abs_self x]
  have hd : 0<d := by dsimp [d]; linarith [neg_abs_le x]
  have he (α : ℝ) : 1-(t/16)*(2*Real.cos (2*α)-2*Real.cos k)=
      c*Real.cos α^2+d*Real.sin α^2 := by
    have hcos : Real.cos (2*α)=Real.cos α^2-Real.sin α^2 := by
      nlinarith [Real.cos_two_mul α,Real.sin_sq_add_cos_sq α]
    rw [hcos]
    dsimp [c,d,x]
    have hu : Real.cos α^2+Real.sin α^2=1 := by nlinarith [Real.sin_sq_add_cos_sq α]
    calc
      _=(1+t/8*Real.cos k)*(Real.cos α^2+Real.sin α^2)-
          t/8*(Real.cos α^2-Real.sin α^2) := by rw [hu]; ring
      _=_ := by ring
  simp_rw [he]
  rw [TransferSteps.reciprocal_quadratic_full c d hc hd]
  have hcd : c*d=1+x*Real.cos k-x^2*Real.sin k^2/4 := by
    dsimp [c,d]
    nlinarith [congrArg (fun a : ℝ => x^2*a) (Real.sin_sq_add_cos_sq k)]
  have hR : R halfFlux k t=halfClock k x := by
    have hh := prop5a k x (abs_lt.mp hx)
    simpa only [x,show 4*(t/4)=t by ring] using hh
  rw [hR,hcd]
  dsimp [halfClock]
  field_simp [Real.pi_ne_zero]

theorem prop5c_constant_term_resolvent (k t : ℝ) (ht : |t|<4) :
    HasSum (fun d : ℕ => (t/16)^d * (2*Real.pi)⁻¹ *
      ∫ α in (0:ℝ)..2*Real.pi, (2*Real.cos (2*α)-2*Real.cos k)^d)
      (R halfFlux k t) := by
  let step : ℝ→ℝ := fun α => 2*Real.cos (2*α)-2*Real.cos k
  let ρ := |t|/4
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ<1 := by dsimp [ρ]; linarith
  have hb (α : ℝ) : |(t/16)*step α|≤ρ := by
    have hs : |step α|≤4 := by
      calc
        _≤|2*Real.cos (2*α)|+|2*Real.cos k| := by
          simpa using abs_sub_le (2*Real.cos (2*α)) 0 (2*Real.cos k)
        _≤4 := by
          simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
          linarith [Real.abs_cos_le_one (2*α),Real.abs_cos_le_one k]
    rw [abs_mul,abs_div]
    norm_num
    dsimp [ρ]
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg t)]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 2*Real.pi)
    (F := fun d α => ((t/16)*step α)^d)
    (f := fun α => (1-(t/16)*step α)⁻¹)
    (fun d _ => ρ^d)
    (fun d => (by dsimp [step]; fun_prop : Continuous (fun α => ((t/16)*step α)^d)).aestronglyMeasurable)
    (fun d => Filter.Eventually.of_forall fun α _ => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb α) d)
    (Filter.Eventually.of_forall fun α _ => summable_geometric_of_lt_one hρ hρ1)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun α _ => by
      simpa only [one_div] using hasSum_geometric_of_norm_lt_one
        (show ‖(t/16)*step α‖<1 by simpa only [Real.norm_eq_abs] using (hb α).trans_lt hρ1))
  have hh := hsum.mul_left ((2*Real.pi)⁻¹)
  rw [prop5c_constant_term_integral k t ht] at hh
  convert hh using 1
  funext d
  simp only [mul_pow,intervalIntegral.integral_const_mul,step]
  ring

theorem prop5c_binomial_support (d : ℕ) (ell : ℤ) :
    halfLayerBinomial d ell =
      @ite ℕ (Allowed d ell) (Classical.propDecidable _)
        ((d.choose ((d-ell.natAbs)/2))^2) 0 := by
  classical
  by_cases hA : Allowed d ell
  · rw [if_pos hA]
    obtain ⟨m,hm⟩ := hA
    cases ell with
    | ofNat l =>
      simp only [Int.ofNat_eq_natCast,Int.natAbs_natCast] at *
      change d=l+2*m at hm
      have hcond : 0≤(d:ℤ)+(l:ℤ) ∧ (d:ℤ)+(l:ℤ)≤2*d ∧
          Even ((d:ℤ)+(l:ℤ)) := by
        refine ⟨by omega,by omega,⟨(l:ℤ)+m,by omega⟩⟩
      unfold halfLayerBinomial
      rw [if_pos hcond]
      have hk : (((d:ℤ)+(l:ℤ))/2).toNat=d-m := by omega
      have hn : (d-l)/2=m := by omega
      rw [hk,hn,Nat.choose_symm (by omega : m≤d)]
    | negSucc l =>
      change d=(l+1)+2*m at hm
      have hcond : 0≤(d:ℤ)+(Int.negSucc l) ∧ (d:ℤ)+(Int.negSucc l)≤2*d ∧
          Even ((d:ℤ)+(Int.negSucc l)) := by
        refine ⟨by omega,by omega,⟨(m:ℤ),by omega⟩⟩
      unfold halfLayerBinomial
      rw [if_pos hcond]
      have hk : (((d:ℤ)+Int.negSucc l)/2).toNat=m := by omega
      have hn : (d-(Int.negSucc l).natAbs)/2=m := by change (d-(l+1))/2=m; omega
      rw [hk,hn]
  · rw [if_neg hA]
    unfold halfLayerBinomial
    rw [if_neg]
    intro h
    apply hA
    rcases h.2.2 with ⟨r,hr⟩
    refine ⟨(d-ell.natAbs)/2,?_⟩
    cases ell with
    | ofNat l =>
      simp only [Int.ofNat_eq_natCast] at *
      change d=l+2*((d-l)/2)
      omega
    | negSucc l => change d=(l+1)+2*((d-(l+1))/2); omega

theorem prop5c (d : ℕ) (ell : ℤ) :
    (16:ℂ)^d * layerTaylor halfFlux ell d =
      (-1:ℂ)^d*(halfLayerBinomial d ell : ℂ) := by
  -- Proposition 4.3: expand the two-angle resolvent, factor its
  -- Laurent step, take equal auxiliary-circle choices, then select w^(-ell).
  have hcoef (k : ℝ) : (16:ℂ)^d*taylor (fun t : ℝ => (R halfFlux k t:ℂ)) d =
      ∫ α : ℝ, ((2*Real.cos (2*α)-2*Real.cos k:ℝ):ℂ)^d ∂ProveSiteRes.angleLaw := by
    have hb (α : ℝ) : |2*Real.cos (2*α)-2*Real.cos k|≤4 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos (2*α),Real.cos_le_one (2*α),
        Real.neg_one_le_cos k,Real.cos_le_one k]
    have hh := TransferSteps.averaged_geometric_coefficient
      (fun α => 2*Real.cos (2*α)-2*Real.cos k) (fun t => R halfFlux k t)
      (fun α => by fun_prop) hb
      (fun t ht => (prop5c_constant_term_integral k t ht).symm) d
    have ha : AnalyticAt ℝ (fun t : ℝ => R halfFlux k t) 0 :=
      (prop7.analytic halfFlux k 0 (by norm_num)).comp (analyticAt_const.prod analyticAt_id)
    rw [LayerProofs.taylor_ofReal _ _ ha.contDiffAt,ProveSiteRes.angle_integral]
    simp_rw [← Complex.ofReal_pow,intervalIntegral.integral_ofReal]
    exact_mod_cast hh
  rw [LayerProofs.layer_coefficient_integral]
  calc
    _ = (2*Real.pi:ℂ)⁻¹*(∫ k in (0:ℝ)..2*Real.pi,
        phase (-(ell:ℝ)*k)*((16:ℂ)^d*taylor (fun t : ℝ => (R halfFlux k t:ℂ)) d)) := by
      simp_rw [show ∀ k : ℝ, phase (-(ell:ℝ)*k)*
        ((16:ℂ)^d*taylor (fun t : ℝ => (R halfFlux k t:ℂ)) d) =
        (16:ℂ)^d*(phase (-(ell:ℝ)*k)*taylor (fun t : ℝ => (R halfFlux k t:ℂ)) d)
          by intro k; ring]
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = ∫ k : ℝ, phase (-(ell:ℝ)*k)*
        (∫ α : ℝ, ((2*Real.cos (2*α)-2*Real.cos k:ℝ):ℂ)^d ∂ProveSiteRes.angleLaw)
          ∂ProveSiteRes.angleLaw := by simp_rw [hcoef]; rw [ProveSiteRes.angle_integral]
    _ = _ := by
      rw [TransferSteps.half_power_fourier,TransferSteps.squared_binomial_selection]
      simp [halfLayerBinomial]

theorem prop5c_centre : (centreError halfFlux 1,centreError halfFlux 2) = (-1/2,1/8) := by
  have hs (d : ℕ) (ell : ℤ) (h : d<ell.natAbs) : layerTaylor halfFlux ell d=0 := by
    have hh := prop5c d ell
    rw [prop5c_binomial_support] at hh
    have hn : ¬Allowed d ell := by rintro ⟨n,hn⟩; omega
    rw [if_neg hn,Nat.cast_zero,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))
  have h1 := TransferSteps.centre_layers_with_support halfFlux prop5b 1 (hs 1)
  have h2 := TransferSteps.centre_layers_with_support halfFlux prop5b 2 (hs 2)
  have h11 := prop5c 1 1
  have h12 := prop5c 2 1
  have h22 := prop5c 2 2
  norm_num [Finset.sum_range_succ] at h1 h2
  norm_num [halfLayerBinomial] at h11 h12 h22
  apply Prod.ext <;> apply Complex.ofReal_injective
  · push_cast
    linear_combination h1+(1/2:ℂ)*h11
  · push_cast
    linear_combination h2+(32:ℂ)*h12+(1/8:ℂ)*h22

/-- The uniquely specified meromorphic continuation of cot ψ(v). Values at
its poles are totalised; identities below are away from those poles. -/
def IsJacobiCS (x : ℝ) (cs : ℂ → ℂ) : Prop :=
  MeromorphicOn cs Set.univ ∧
  (∀ z : ℂ, AnalyticAt ℂ cs z ∨
    Tendsto (fun a => ‖cs a‖) (𝓝[≠] z) atTop) ∧
  (∀ v : ℝ, 0 < v → v < K x → cs v = (realCs x v : ℂ))
/-- Example 7.4: the real angle at a positive quarter period. -/
theorem prop5d_complementary_quarter (m : ℝ) (hm : |m|<1) :
    0<K m ∧ oneSiteAngle m (K m)=Real.pi/2 := by
  have hc := elliptic_integrand_continuous m hm
  have hd (s : ℝ) : HasDerivAt (oneSiteTime m) ((delta m s)⁻¹) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hmono : StrictMono (oneSiteTime m) :=
    strictMono_of_hasDerivAt_pos hd (fun s => inv_pos.mpr (ExampleProofs.delta_positive m hm s))
  have hK : oneSiteTime m (Real.pi/2)=K m := rfl
  have h0 : oneSiteTime m 0=0 := by simp [oneSiteTime]
  refine ⟨?_,?_⟩
  · simpa only [hK,h0] using hmono Real.pi_div_two_pos
  · apply hmono.injective
    exact ((ExampleProofs.inverse_elliptic_time m hm).1 (K m)).trans hK.symm

/-- Example 7.4: on the quarter interval 0 < v < K(x) the one-site angle lies
in (0, π/2). -/
theorem prop5d_angle_quarter_interval (x : ℝ) (hx : x∈band) (v : ℝ) (hv : v∈Ioo 0 (K x)) :
    0<oneSiteAngle x v ∧ oneSiteAngle x v<Real.pi/2 := by
  have hd (v : ℝ) : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hmono : StrictMono (oneSiteAngle x) := strictMono_of_hasDerivAt_pos hd
    (fun v => ExampleProofs.delta_positive x (abs_lt.mpr hx) _)
  have hc := elliptic_integrand_continuous x (abs_lt.mpr hx)
  have hT (a : ℝ) : HasDerivAt (oneSiteTime x) ((delta x a)⁻¹) a :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hTm : StrictMono (oneSiteTime x) := strictMono_of_hasDerivAt_pos hT
    (fun a => inv_pos.mpr (ExampleProofs.delta_positive x (abs_lt.mpr hx) a))
  have h0 : oneSiteAngle x 0=0 := by
    have hh := Function.leftInverse_invFun hTm.injective (0:ℝ)
    simpa only [oneSiteTime,intervalIntegral.integral_same,oneSiteAngle] using hh
  have hK := (prop5d_complementary_quarter x (abs_lt.mpr hx)).2
  constructor
  · simpa only [h0] using hmono hv.1
  · simpa only [hK] using hmono hv.2

/-- Example 7.4: the one-site angle starts at zero. -/
theorem prop5d_angle_zero (x : ℝ) (hx : x∈band) : oneSiteAngle x 0=0 := by
  have hc := elliptic_integrand_continuous x (abs_lt.mpr hx)
  have hT (a : ℝ) : HasDerivAt (oneSiteTime x) ((delta x a)⁻¹) a :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hTm : StrictMono (oneSiteTime x) := strictMono_of_hasDerivAt_pos hT
    (fun a => inv_pos.mpr (ExampleProofs.delta_positive x (abs_lt.mpr hx) a))
  have hh := Function.leftInverse_invFun hTm.injective (0:ℝ)
  simpa only [oneSiteTime,intervalIntegral.integral_same,oneSiteAngle] using hh

theorem prop5d_dn_derivative (x v : ℝ) (hx : x∈band) :
    HasDerivAt (fun a => delta x (oneSiteAngle x a))
      (-x^2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v)) v := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hs := (Real.hasDerivAt_sin (oneSiteAngle x v)).comp v hθ
  have hdpos := ExampleProofs.delta_positive x (abs_lt.mpr hx) (oneSiteAngle x v)
  have hh := ((hasDerivAt_const v 1).sub ((hs.pow 2).const_mul (x^2))).sqrt
    (Real.sqrt_pos.mp hdpos).ne'
  convert! hh using 1
  dsimp [delta]
  field_simp [show Real.sqrt (1-x^2*Real.sin (oneSiteAngle x v)^2)≠0 from hdpos.ne']
  <;> ring_nf <;> field_simp [show Real.sqrt (1-x^2*Real.sin (oneSiteAngle x v)^2)≠0 from hdpos.ne']
  <;> ring

/-- Example 7.4: the real derivative of the reciprocal 1/cs is δ(θ)/cos²θ
wherever cos θ ≠ 0, θ being the one-site angle. -/
theorem prop5d_inverse_cs_derivative (x v : ℝ) (hx : x∈band)
    (hv : Real.cos (oneSiteAngle x v)≠0) :
    HasDerivAt (fun a => (realCs x a)⁻¹)
      (delta x (oneSiteAngle x v)/Real.cos (oneSiteAngle x v)^2) v := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hs := (Real.hasDerivAt_sin (oneSiteAngle x v)).comp v hθ
  have hc := (Real.hasDerivAt_cos (oneSiteAngle x v)).comp v hθ
  simp only [realCs,inv_div]
  convert! hs.div hc hv using 1
  simp only [Function.comp_apply]
  field_simp [hv]
  nlinarith [congrArg (fun a : ℝ => delta x (oneSiteAngle x v)*a)
    (Real.sin_sq_add_cos_sq (oneSiteAngle x v))]

theorem prop5d_inverse_cs_second_order (x v : ℝ) (hx : x∈band)
    (hv : Real.cos (oneSiteAngle x v)≠0) :
    HasDerivAt (deriv (fun a => (realCs x a)⁻¹))
      ((2-x^2)*(realCs x v)⁻¹+2*(1-x^2)*((realCs x v)⁻¹)^3) v := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hc := (Real.hasDerivAt_cos (oneSiteAngle x v)).comp v hθ
  have hd := prop5d_dn_derivative x v hx
  have hpos := ExampleProofs.delta_positive x (abs_lt.mpr hx) (oneSiteAngle x v)
  have hd2 : delta x (oneSiteAngle x v)^2=1-x^2*Real.sin (oneSiteAngle x v)^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hpos).le
  have hg : HasDerivAt
      (fun a => delta x (oneSiteAngle x a)/Real.cos (oneSiteAngle x a)^2)
      ((2-x^2)*(realCs x v)⁻¹+2*(1-x^2)*((realCs x v)⁻¹)^3) v := by
    have hh := hd.div (hc.pow 2) (pow_ne_zero 2 hv)
    convert! hh using 1
    simp only [realCs,inv_div,Function.comp_apply,Pi.pow_apply,Pi.div_apply]
    field_simp [hv]
    norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat]
    linear_combination 2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v)*
      (Real.sin_sq_add_cos_sq (oneSiteAngle x v)) -
      2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v)*hd2
  have he : deriv (fun a => (realCs x a)⁻¹)=ᶠ[𝓝 v]
      (fun a => delta x (oneSiteAngle x a)/Real.cos (oneSiteAngle x a)^2) := by
    filter_upwards [hc.continuousAt.eventually_ne hv] with a ha
    exact (prop5d_inverse_cs_derivative x a hx ha).deriv
  exact hg.congr_of_eventuallyEq he

theorem prop5d_real_cs_positive (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    0<realCs x v := by
  have ha := prop5d_angle_quarter_interval x hx v hv
  have hs := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
  exact div_pos hc hs

theorem exists_jacobi_cs (x : ℝ) (hx : x ∈ band) : ∃ cs : ℂ → ℂ, IsJacobiCS x cs := by 
  -- Example 7.4: the meromorphic coordinate is supplied by the
  -- actual complete level flow through the physical resolved stop.
  -- At x=0 the printed quartic degenerates to the elementary cotangent.
  have hex : ∃ T : ℂ → ℂ, MeromorphicNFOn T univ ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      HasDerivAt T 1 0 ∧ ∀ z, AnalyticAt ℂ T z → deriv (deriv T) z=
        ((2-x^2:ℝ):ℂ)*T z+2*((1-x^2:ℝ):ℂ)*T z^3 := by
    by_cases hx0 : x=0
    · subst x
      simpa only [zero_pow (by decide : 2≠0),sub_zero,Complex.ofReal_ofNat,
        Complex.ofReal_one,mul_one] using PoissonSteps.zero_tangent_data
    · exact PoissonSteps.physical_half_scalar (f:=halfFlux) rfl
        prop5a_polynomial prop5a_cleared_trace x ⟨abs_pos.mpr hx0,abs_lt.mpr hx⟩
  obtain ⟨T,hT,hTa,hT0,hTd,hODE'⟩ := hex
  let a : ℂ := ((1-x^2:ℝ):ℂ)
  let P : ℂ→ℂ := fun w => (1+a)*w+2*a*w^3
  have hTm := hT.meromorphicOn
  have hODE : ∀ z, AnalyticAt ℂ T z → deriv (deriv T) z=P (T z) := by
    intro z hz
    have hh := hODE' z hz
    dsimp [P,a]
    push_cast at hh ⊢
    linear_combination hh
  have hθd (v : ℝ) : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hθm : StrictMono (oneSiteAngle x) := strictMono_of_hasDerivAt_pos hθd
    (fun v => ExampleProofs.delta_positive x (abs_lt.mpr hx) _)
  have hθc : Continuous (oneSiteAngle x) := continuous_iff_continuousAt.mpr
    (fun v => (hθd v).continuousAt)
  let U : Set ℝ := oneSiteAngle x ⁻¹' Ioo (-Real.pi/2) (Real.pi/2)
  have hU : IsOpen U := isOpen_Ioo.preimage hθc
  have hUc : IsPreconnected U := isPreconnected_iff_ordConnected.mpr
    (ordConnected_Ioo.preimage_mono hθm.monotone)
  have hU0 : (0:ℝ)∈U := by
    simp only [U,mem_preimage,mem_Ioo,prop5d_angle_zero x hx]
    constructor <;> linarith [Real.pi_pos]
  have hcos (v : ℝ) (hv : v∈U) : Real.cos (oneSiteAngle x v)≠0 := by
    apply (Real.cos_pos_of_mem_Ioo ?_).ne'
    have hv' : -Real.pi/2<oneSiteAngle x v ∧ oneSiteAngle x v<Real.pi/2 := hv
    exact ⟨by linarith [hv'.1],hv'.2⟩
  let r : ℝ→ℝ := fun v => (realCs x v)⁻¹
  let g : ℝ → (ℂ × ℂ) := fun v => ((r v:ℂ),((deriv r v:ℝ):ℂ))
  have hg (v : ℝ) (hv : v∈U) : HasDerivAt g ((g v).2,(1:ℂ)^2*P (g v).1) v := by
    have hd := prop5d_inverse_cs_derivative x v hx (hcos v hv)
    have hdd := prop5d_inverse_cs_second_order x v hx (hcos v hv)
    have h1 : HasDerivAt (fun v => (r v:ℂ)) ((deriv r v:ℝ):ℂ) v := by
      rw [hd.deriv]
      exact hd.ofReal_comp
    have h2 := hdd.ofReal_comp
    convert! h1.prodMk h2 using 1
    dsimp [g,P,r,a]
    push_cast
    ext <;> ring
  have hval : (T ((0:ℂ)+1*(0:ℝ)),(1:ℂ)*deriv T ((0:ℂ)+1*(0:ℝ)))=g 0 := by
    have hd := prop5d_inverse_cs_derivative x 0 hx (by simp [prop5d_angle_zero x hx])
    simp only [Complex.ofReal_zero,mul_zero,add_zero,one_mul,hT0,hTd.deriv,g,r]
    rw [hd.deriv]
    simp [realCs,prop5d_angle_zero x hx,delta]
  have hregular := ExampleProofs.analytic_ode_propagation_on T P (by dsimp [P]; fun_prop)
    (ExampleProofs.normal_form_alternative T hT) hODE 0 1 one_ne_zero g U hU hUc hg 0 hU0
    (by simpa using hTa) hval
  let C := ExampleProofs.normalizedInverse T
  refine ⟨C,ExampleProofs.normalizedInverse_meromorphic T,
    ExampleProofs.normalizedInverse_normal T,?_⟩
  intro v hv hK
  have hangle := prop5d_angle_quarter_interval x hx v ⟨hv,hK⟩
  have hvU : v∈U := ⟨by linarith [hangle.1,Real.pi_pos],hangle.2⟩
  have hreg := hregular v hvU
  simp only [zero_add,one_mul] at hreg
  have he : T (v:ℂ)=((r v:ℝ):ℂ) := congrArg Prod.fst hreg.2
  have hne : T (v:ℂ)≠0 := by
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (prop5d_real_cs_positive x v hx ⟨hv,hK⟩).ne')
  change ExampleProofs.normalizedInverse T (v:ℂ)=(realCs x v:ℂ)
  rw [ExampleProofs.normalizedInverse_regular_value T hTm _ hreg.1 hne,he]
  simp [r]

def jacobiCS (x : ℝ) : ℂ → ℂ := by
  classical
  exact if hx : x ∈ band then Classical.choose (exists_jacobi_cs x hx) else fun _ => 0
def halfComplexU (x : ℝ) (v : ℂ) : ℂ := jacobiCS x v / (Real.sqrt (1+x) : ℂ)
/-- Example 7.4: the real cotangent solution and its second-order equation. -/
theorem prop5d_cs_derivative (x v : ℝ) (hx : x∈band)
    (hv : Real.sin (oneSiteAngle x v)≠0) :
    HasDerivAt (realCs x)
      (-delta x (oneSiteAngle x v)/Real.sin (oneSiteAngle x v)^2) v := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hs := (Real.hasDerivAt_sin (oneSiteAngle x v)).comp v hθ
  have hc := (Real.hasDerivAt_cos (oneSiteAngle x v)).comp v hθ
  convert! hc.div hs hv using 1
  simp only [Function.comp_apply]
  field_simp [hv]
  nlinarith [congrArg (fun a : ℝ => delta x (oneSiteAngle x v)*a)
    (Real.sin_sq_add_cos_sq (oneSiteAngle x v))]

theorem prop5d_cs_second_order (x v : ℝ) (hx : x∈band)
    (hv : Real.sin (oneSiteAngle x v)≠0) :
    HasDerivAt (deriv (realCs x)) (2*realCs x v^3+(2-x^2)*realCs x v) v := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hs := (Real.hasDerivAt_sin (oneSiteAngle x v)).comp v hθ
  have hdpos := ExampleProofs.delta_positive x (abs_lt.mpr hx) (oneSiteAngle x v)
  have hd2 : delta x (oneSiteAngle x v)^2=1-x^2*Real.sin (oneSiteAngle x v)^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hdpos).le
  have hd : HasDerivAt (fun a => delta x (oneSiteAngle x a))
      (-x^2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v)) v := by
    have hh := ((hasDerivAt_const v 1).sub ((hs.pow 2).const_mul (x^2))).sqrt
      (Real.sqrt_pos.mp hdpos).ne'
    convert! hh using 1
    dsimp [delta]
    field_simp [show Real.sqrt (1-x^2*Real.sin (oneSiteAngle x v)^2)≠0 from hdpos.ne']
    <;> ring_nf <;> field_simp [show Real.sqrt (1-x^2*Real.sin (oneSiteAngle x v)^2)≠0 from hdpos.ne']
    <;> ring
  have hg : HasDerivAt
      (fun a => -delta x (oneSiteAngle x a)/Real.sin (oneSiteAngle x a)^2)
      (2*realCs x v^3+(2-x^2)*realCs x v) v := by
    have hh := hd.neg.div (hs.pow 2) (pow_ne_zero 2 hv)
    convert! hh using 1
    dsimp [realCs]
    field_simp [hv]
    nlinarith [congrArg (fun a : ℝ => Real.cos (oneSiteAngle x v)*a) hd2,
      congrArg (fun a : ℝ => Real.cos (oneSiteAngle x v)*a)
        (Real.sin_sq_add_cos_sq (oneSiteAngle x v))]
  have he : deriv (realCs x)=ᶠ[𝓝 v]
      (fun a => -delta x (oneSiteAngle x a)/Real.sin (oneSiteAngle x a)^2) := by
    filter_upwards [hs.continuousAt.eventually_ne hv] with a ha
    exact (prop5d_cs_derivative x a hx ha).deriv
  exact hg.congr_of_eventuallyEq he

theorem prop5d_quartic (x : ℝ) (hx : x ∈ band) (v : ℝ)
    (hv : Real.sin (oneSiteAngle x v) ≠ 0) :
    (deriv (realCs x) v)^2 = (1+realCs x v^2)*(1+realCs x v^2-x^2) := by
  have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
    (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
  have hc := ((Real.hasDerivAt_cos (oneSiteAngle x v)).comp v hθ).div
    ((Real.hasDerivAt_sin (oneSiteAngle x v)).comp v hθ) hv
  have hd : deriv (realCs x) v =
      -delta x (oneSiteAngle x v) / Real.sin (oneSiteAngle x v)^2 := by
    have he : deriv (realCs x) v =
        (-Real.sin (oneSiteAngle x v)*delta x (oneSiteAngle x v)*Real.sin (oneSiteAngle x v)-
          Real.cos (oneSiteAngle x v)*(Real.cos (oneSiteAngle x v)*delta x (oneSiteAngle x v)))/
            Real.sin (oneSiteAngle x v)^2 := hc.deriv
    rw [he]
    field_simp [hv]
    nlinarith [congrArg (fun r : ℝ => delta x (oneSiteAngle x v)*r)
      (Real.sin_sq_add_cos_sq (oneSiteAngle x v))]
  have hp := ExampleProofs.delta_positive x (abs_lt.mpr hx) (oneSiteAngle x v)
  have hδ : delta x (oneSiteAngle x v)^2 =
      1-x^2*Real.sin (oneSiteAngle x v)^2 := by
    apply Real.sq_sqrt
    exact (Real.sqrt_pos.mp hp).le
  rw [hd]
  dsimp [realCs]
  field_simp [hv]
  nlinarith [Real.sin_sq_add_cos_sq (oneSiteAngle x v)]
theorem prop5d_cs_spec (x : ℝ) (hx : x∈band) : IsJacobiCS x (jacobiCS x) := by
  simpa only [jacobiCS,dif_pos hx] using Classical.choose_spec (exists_jacobi_cs x hx)

theorem prop5d_cs_real_germ (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    (fun a : ℝ => jacobiCS x a)=ᶠ[𝓝 v] (fun a => (realCs x a:ℂ)) := by
  filter_upwards [isOpen_Ioo.mem_nhds hv] with a ha
  exact (prop5d_cs_spec x hx).2.2 a ha.1 ha.2

theorem prop5d_cs_real_analytic (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    AnalyticAt ℂ (jacobiCS x) (v:ℂ) := by
  have hangle := prop5d_angle_quarter_interval x hx v hv
  have hs : Real.sin (oneSiteAngle x v)≠0 := (Real.sin_pos_of_pos_of_lt_pi hangle.1
    (by linarith [hangle.2,Real.pi_pos])).ne'
  apply ExampleProofs.meromorphic_real_regular (jacobiCS x) (fun a => (realCs x a:ℂ)) v
    ((prop5d_cs_spec x hx).2.1 (v:ℂ))
    (Complex.continuous_ofReal.continuousAt.comp (prop5d_cs_derivative x v hx hs).continuousAt)
    (prop5d_cs_real_germ x v hx hv)

theorem prop5d_cs_real_deriv (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    deriv (jacobiCS x) (v:ℂ)=((deriv (realCs x) v:ℝ):ℂ) := by
  have hangle := prop5d_angle_quarter_interval x hx v hv
  have hs : Real.sin (oneSiteAngle x v)≠0 := (Real.sin_pos_of_pos_of_lt_pi hangle.1
    (by linarith [hangle.2,Real.pi_pos])).ne'
  have hr := prop5d_cs_derivative x v hx hs
  apply ExampleProofs.complex_deriv_real_model (jacobiCS x) (fun a => (realCs x a:ℂ)) v _
    (prop5d_cs_real_analytic x v hx hv) _ (prop5d_cs_real_germ x v hx hv)
  rw [hr.deriv]
  convert! hr.ofReal_comp using 1

theorem prop5d_cs_real_second_deriv (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    deriv (deriv (jacobiCS x)) (v:ℂ)=((2*realCs x v^3+(2-x^2)*realCs x v:ℝ):ℂ) := by
  have hangle := prop5d_angle_quarter_interval x hx v hv
  have hs : Real.sin (oneSiteAngle x v)≠0 := (Real.sin_pos_of_pos_of_lt_pi hangle.1
    (by linarith [hangle.2,Real.pi_pos])).ne'
  have hg : HasDerivAt (fun a => ((deriv (realCs x) a:ℝ):ℂ))
      ((2*realCs x v^3+(2-x^2)*realCs x v:ℝ):ℂ) v := by
    convert! (prop5d_cs_second_order x v hx hs).ofReal_comp using 1
  have he : (fun a : ℝ => deriv (jacobiCS x) a)=ᶠ[𝓝 v]
      (fun a => ((deriv (realCs x) a:ℝ):ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with a ha
    exact prop5d_cs_real_deriv x a hx ha
  exact ExampleProofs.complex_deriv_real_model (deriv (jacobiCS x)) _ v _
    (prop5d_cs_real_analytic x v hx hv).deriv hg he

/-- Example 7.4: the complex `jacobiCS` satisfies the second-order equation
cs'' = 2cs³ + (2 − x²)cs away from its poles. -/
theorem prop5d_cs_complex_second_order (x : ℝ) (hx : x∈band) :
    ∀ z : ℂ, deriv (deriv (jacobiCS x))=ᶠ[𝓝[≠] z]
      (fun a => 2*jacobiCS x a^3+((2-x^2:ℝ):ℂ)*jacobiCS x a) := by
  have hcs := (prop5d_cs_spec x hx).1
  have hleft := hcs.deriv.deriv
  have htwo : MeromorphicOn (fun _ : ℂ => (2:ℂ)) univ := by
    intro z hz
    exact analyticAt_const.meromorphicAt
  have hcoef : MeromorphicOn (fun _ : ℂ => ((2-x^2:ℝ):ℂ)) univ := by
    intro z hz
    exact analyticAt_const.meromorphicAt
  have hright : MeromorphicOn (fun a => 2*jacobiCS x a^3+((2-x^2:ℝ):ℂ)*jacobiCS x a) univ :=
    (htwo.mul (hcs.pow 3)).add (hcoef.mul hcs)
  have hK := (prop5d_complementary_quarter x (abs_lt.mpr hx)).1
  apply ExampleProofs.meromorphic_real_identity _ _ hleft hright (K x/2)
  filter_upwards [isOpen_Ioo.mem_nhds (show K x/2∈Ioo 0 (K x) by constructor <;> linarith)] with a ha
  rw [prop5d_cs_real_second_deriv x a hx ha,(prop5d_cs_spec x hx).2.2 a ha.1 ha.2]
  push_cast
  ring

/-- Example 7.4: the shifted model i·δ(θ(v)) solves the same second-order
equation, starting from (i, 0). -/
theorem prop5d_shift_model (x : ℝ) (hx : x∈band) :
    let g : ℝ → (ℂ × ℂ) := fun v =>
      (Complex.I*(delta x (oneSiteAngle x v):ℂ),
        -Complex.I*(x^2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v):ℝ))
    g 0=(Complex.I,0) ∧
      ∀ v, HasDerivAt g ((g v).2,2*(g v).1^3+((2-x^2:ℝ):ℂ)*(g v).1) v := by
  let g : ℝ → (ℂ × ℂ) := fun v =>
    (Complex.I*(delta x (oneSiteAngle x v):ℂ),
      -Complex.I*(x^2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v):ℝ))
  change g 0=(Complex.I,0) ∧ _
  constructor
  · simp [g,prop5d_angle_zero x hx,delta]
  · intro v
    have hθ : HasDerivAt (oneSiteAngle x) (delta x (oneSiteAngle x v)) v :=
      (ExampleProofs.inverse_elliptic_time x (abs_lt.mpr hx)).2 v
    have hs := (Real.hasDerivAt_sin _).comp v hθ
    have hc := (Real.hasDerivAt_cos _).comp v hθ
    have hδ := prop5d_dn_derivative x v hx
    have hfirst := hδ.ofReal_comp.const_mul Complex.I
    have hsecond := (((hs.const_mul (x^2)).mul hc).ofReal_comp).const_mul (-Complex.I)
    have hp := ExampleProofs.delta_positive x (abs_lt.mpr hx) (oneSiteAngle x v)
    have hδ2 : (delta x (oneSiteAngle x v):ℂ)^2=
        (1:ℂ)-(x:ℂ)^2*(Real.sin (oneSiteAngle x v):ℂ)^2 := by
      exact_mod_cast Real.sq_sqrt (Real.sqrt_pos.mp hp).le
    have hunit : (Real.sin (oneSiteAngle x v):ℂ)^2+(Real.cos (oneSiteAngle x v):ℂ)^2=1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (oneSiteAngle x v)
    convert! hfirst.prodMk hsecond using 1
    dsimp [g]
    push_cast
    ext
    · ring
    · have hI3 : Complex.I^3= -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
      simp only [mul_pow,hI3,← Complex.ofReal_sin,← Complex.ofReal_cos]
      linear_combination -2*Complex.I*(delta x (oneSiteAngle x v):ℂ)*hδ2 +
        Complex.I*(x:ℂ)^2*(delta x (oneSiteAngle x v):ℂ)*hunit

theorem prop5d_cs_ode_at_regular (x : ℝ) (hx : x∈band) (z : ℂ)
    (hz : AnalyticAt ℂ (jacobiCS x) z) :
    deriv (deriv (jacobiCS x)) z=2*jacobiCS x z^3+((2-x^2:ℝ):ℂ)*jacobiCS x z := by
  apply ExampleProofs.regular_identity _ _ z (prop5d_cs_complex_second_order x hx z) hz.deriv.deriv
  exact (analyticAt_const.mul (hz.pow 3)).add (analyticAt_const.mul hz)

/-- Example 7.4: the complementary model −i·sin θ, at the complementary modulus
√(1 − x²), solves the complementary second-order equation, starting from (0, −i). -/
theorem prop5d_complementary_sine_model (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    let m := Real.sqrt (1-x^2)
    let g : ℝ → (ℂ × ℂ) := fun v =>
      (-Complex.I*(Real.sin (oneSiteAngle m v):ℂ),
        -Complex.I*(Real.cos (oneSiteAngle m v)*delta m (oneSiteAngle m v):ℝ))
    g 0=(0,-Complex.I) ∧ ∀ v, HasDerivAt g
      ((g v).2,(-Complex.I)^2*(((2-x^2:ℝ):ℂ)*(g v).1+2*((1-x^2:ℝ):ℂ)*(g v).1^3)) v := by
  let m := Real.sqrt (1-x^2)
  have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr hx.2
  have hm2 : m^2=1-x^2 := Real.sq_sqrt (by linarith)
  have hm : m∈band := by
    constructor
    · linarith [Real.sqrt_nonneg (1-x^2)]
    · apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
      have := sq_pos_of_ne_zero (abs_pos.mp hx.1)
      nlinarith
  let g : ℝ → (ℂ × ℂ) := fun v =>
    (-Complex.I*(Real.sin (oneSiteAngle m v):ℂ),
      -Complex.I*(Real.cos (oneSiteAngle m v)*delta m (oneSiteAngle m v):ℝ))
  change g 0=(0,-Complex.I) ∧ _
  constructor
  · simp [g,prop5d_angle_zero m hm,delta]
  · intro v
    have hθ : HasDerivAt (oneSiteAngle m) (delta m (oneSiteAngle m v)) v :=
      (ExampleProofs.inverse_elliptic_time m (abs_lt.mpr hm)).2 v
    have hs := (Real.hasDerivAt_sin _).comp v hθ
    have hc := (Real.hasDerivAt_cos _).comp v hθ
    have hd := prop5d_dn_derivative m v hm
    have hfirst := hs.ofReal_comp.const_mul (-Complex.I)
    have hsecond := ((hc.mul hd).ofReal_comp).const_mul (-Complex.I)
    have hp := ExampleProofs.delta_positive m (abs_lt.mpr hm) (oneSiteAngle m v)
    have hd2 : (delta m (oneSiteAngle m v):ℂ)^2=
        (1:ℂ)-(m:ℂ)^2*(Real.sin (oneSiteAngle m v):ℂ)^2 := by
      exact_mod_cast Real.sq_sqrt (Real.sqrt_pos.mp hp).le
    have hu : (Real.sin (oneSiteAngle m v):ℂ)^2+(Real.cos (oneSiteAngle m v):ℂ)^2=1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (oneSiteAngle m v)
    have hmC : (m:ℂ)^2=1-(x:ℂ)^2 := by exact_mod_cast hm2
    convert! hfirst.prodMk hsecond using 1
    dsimp [g]
    push_cast
    ext
    · ring
    · have hMI2 : (-Complex.I)^2=(-1:ℂ) := by simp [Complex.I_sq]
      have hMI3 : (-Complex.I)^3=Complex.I := by rw [pow_succ,hMI2]; ring
      simp only [mul_pow,hMI2,hMI3,
        ← Complex.ofReal_sin,← Complex.ofReal_cos]
      linear_combination -Complex.I*(Real.sin (oneSiteAngle m v):ℂ)*hd2 -
        Complex.I*(m:ℂ)^2*(Real.sin (oneSiteAngle m v):ℂ)*hu -
        Complex.I*(Real.sin (oneSiteAngle m v):ℂ)*(1-2*(Real.sin (oneSiteAngle m v):ℂ)^2)*hmC

theorem prop5d_inverse_real_value (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    ExampleProofs.normalizedInverse (jacobiCS x) (v:ℂ)=(((realCs x v)⁻¹:ℝ):ℂ) := by
  have hreal := (prop5d_cs_spec x hx).2.2 v hv.1 hv.2
  have hne : jacobiCS x (v:ℂ)≠0 := by
    rw [hreal]
    exact Complex.ofReal_ne_zero.mpr (prop5d_real_cs_positive x v hx hv).ne'
  rw [ExampleProofs.normalizedInverse_regular_value _ (prop5d_cs_spec x hx).1 _
    (prop5d_cs_real_analytic x v hx hv) hne,hreal,Complex.ofReal_inv]

theorem prop5d_inverse_real_analytic (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    AnalyticAt ℂ (ExampleProofs.normalizedInverse (jacobiCS x)) (v:ℂ) := by
  have hreal := (prop5d_cs_spec x hx).2.2 v hv.1 hv.2
  have hne : jacobiCS x (v:ℂ)≠0 := by
    rw [hreal]
    exact Complex.ofReal_ne_zero.mpr (prop5d_real_cs_positive x v hx hv).ne'
  exact ExampleProofs.normalizedInverse_regular_analytic _ (prop5d_cs_spec x hx).1 _
    (prop5d_cs_real_analytic x v hx hv) hne

theorem prop5d_inverse_real_germ (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    (fun a : ℝ => ExampleProofs.normalizedInverse (jacobiCS x) a)=ᶠ[𝓝 v]
      (fun a => (((realCs x a)⁻¹:ℝ):ℂ)) := by
  filter_upwards [isOpen_Ioo.mem_nhds hv] with a ha
  exact prop5d_inverse_real_value x a hx ha

theorem prop5d_inverse_real_deriv (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    deriv (ExampleProofs.normalizedInverse (jacobiCS x)) (v:ℂ)=
      ((deriv (fun a => (realCs x a)⁻¹) v:ℝ):ℂ) := by
  have ha := prop5d_angle_quarter_interval x hx v hv
  have hc : Real.cos (oneSiteAngle x v)≠0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩).ne'
  have hr := prop5d_inverse_cs_derivative x v hx hc
  apply ExampleProofs.complex_deriv_real_model _ (fun a => (((realCs x a)⁻¹:ℝ):ℂ)) v _
    (prop5d_inverse_real_analytic x v hx hv) _ (prop5d_inverse_real_germ x v hx hv)
  rw [hr.deriv]
  convert! hr.ofReal_comp using 1

theorem prop5d_inverse_real_second_deriv (x v : ℝ) (hx : x∈band) (hv : v∈Ioo 0 (K x)) :
    deriv (deriv (ExampleProofs.normalizedInverse (jacobiCS x))) (v:ℂ)=
      (((2-x^2)*(realCs x v)⁻¹+2*(1-x^2)*((realCs x v)⁻¹)^3:ℝ):ℂ) := by
  have ha := prop5d_angle_quarter_interval x hx v hv
  have hc : Real.cos (oneSiteAngle x v)≠0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩).ne'
  have hg : HasDerivAt (fun a => ((deriv (fun r => (realCs x r)⁻¹) a:ℝ):ℂ))
      (((2-x^2)*(realCs x v)⁻¹+2*(1-x^2)*((realCs x v)⁻¹)^3:ℝ):ℂ) v := by
    convert! (prop5d_inverse_cs_second_order x v hx hc).ofReal_comp using 1
  have he : (fun a : ℝ => deriv (ExampleProofs.normalizedInverse (jacobiCS x)) a)=ᶠ[𝓝 v]
      (fun a => ((deriv (fun r => (realCs x r)⁻¹) a:ℝ):ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with a ha
    exact prop5d_inverse_real_deriv x a hx ha
  exact ExampleProofs.complex_deriv_real_model _ _ v _
    (prop5d_inverse_real_analytic x v hx hv).deriv hg he

theorem prop5d_inverse_complex_ode (x : ℝ) (hx : x∈band) (z : ℂ)
    (hz : AnalyticAt ℂ (ExampleProofs.normalizedInverse (jacobiCS x)) z) :
    let H := ExampleProofs.normalizedInverse (jacobiCS x)
    deriv (deriv H) z=((2-x^2:ℝ):ℂ)*H z+2*((1-x^2:ℝ):ℂ)*H z^3 := by
  let H := ExampleProofs.normalizedInverse (jacobiCS x)
  let P : ℂ→ℂ := fun a => ((2-x^2:ℝ):ℂ)*a+2*((1-x^2:ℝ):ℂ)*a^3
  have hH : MeromorphicOn H univ := ExampleProofs.normalizedInverse_meromorphic _
  have hright : MeromorphicOn (fun a => P (H a)) univ := by
    intro a ha
    exact ((analyticAt_const.meromorphicAt).mul (hH a ha)).add
      ((analyticAt_const.meromorphicAt).mul ((hH a ha).pow 3))
  have he : ∀ z : ℂ, deriv (deriv H)=ᶠ[𝓝[≠] z] (fun a => P (H a)) := by
    have hK := (prop5d_complementary_quarter x (abs_lt.mpr hx)).1
    apply ExampleProofs.meromorphic_real_identity _ _ hH.deriv.deriv hright (K x/2)
    filter_upwards [isOpen_Ioo.mem_nhds (show K x/2∈Ioo 0 (K x) by constructor <;> linarith)] with a ha
    rw [prop5d_inverse_real_second_deriv x a hx ha]
    dsimp [P,H]
    rw [prop5d_inverse_real_value x a hx ha]
    push_cast
    ring
  apply ExampleProofs.regular_identity _ _ z (he z) hz.deriv.deriv
  exact (analyticAt_const.mul hz).add (analyticAt_const.mul (hz.pow 3))

theorem prop5d_inverse_initial (x : ℝ) (hx : x∈band) :
    let H := ExampleProofs.normalizedInverse (jacobiCS x)
    AnalyticAt ℂ H 0 ∧ H 0=0 ∧ deriv H 0=1 := by
  let H := ExampleProofs.normalizedInverse (jacobiCS x)
  let g : ℝ→ℂ := fun a => (((realCs x a)⁻¹:ℝ):ℂ)
  have hg : HasDerivAt g 1 0 := by
    have hh := prop5d_inverse_cs_derivative x 0 hx (by simp [prop5d_angle_zero x hx])
    convert! hh.ofReal_comp using 1 <;> simp [prop5d_angle_zero x hx,delta]
  have he : (fun a : ℝ => H a)=ᶠ[𝓝[>] (0:ℝ)] g := by
    have hK := (prop5d_complementary_quarter x (abs_lt.mpr hx)).1
    filter_upwards [(eventually_lt_nhds hK).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a ha hpa
    exact prop5d_inverse_real_value x a hx ⟨hpa,ha⟩
  have hh := ExampleProofs.model_from_right H g 0 1
    (ExampleProofs.normalizedInverse_normal _ 0) hg he
  simpa only [g,realCs,prop5d_angle_zero x hx,Real.cos_zero,Real.sin_zero,div_zero,_root_.inv_zero,
    Complex.ofReal_zero] using hh

theorem prop5d_imaginary_descent (x depth : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (hd : 0 < depth) (hK : depth ≤ Kperp x) :
    jacobiCS x (-Complex.I*depth) = Complex.I /
      (Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) depth) : ℂ) := by 
  have hb : x∈band := abs_lt.mp hx.2
  let m := Real.sqrt (1-x^2)
  have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr hx.2
  have hm : m∈band := by
    constructor
    · linarith [Real.sqrt_nonneg (1-x^2)]
    · apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
      have := sq_pos_of_ne_zero (abs_pos.mp hx.1)
      nlinarith
  let H := ExampleProofs.normalizedInverse (jacobiCS x)
  let P : ℂ→ℂ := fun a => ((2-x^2:ℝ):ℂ)*a+2*((1-x^2:ℝ):ℂ)*a^3
  let g : ℝ → (ℂ × ℂ) := fun v =>
    (-Complex.I*(Real.sin (oneSiteAngle m v):ℂ),
      -Complex.I*(Real.cos (oneSiteAngle m v)*delta m (oneSiteAngle m v):ℝ))
  have hP : ContDiff ℝ 1 P := by dsimp [P]; fun_prop
  have hg : ∀ v, HasDerivAt g ((g v).2,(-Complex.I)^2*P (g v).1) v :=
    (prop5d_complementary_sine_model x hx).2
  have hinit := prop5d_inverse_initial x hb
  change AnalyticAt ℂ H 0 ∧ H 0=0 ∧ deriv H 0=1 at hinit
  have hval : (H 0,(-Complex.I)*deriv H 0)=g 0 := by
    rw [hinit.2.1,hinit.2.2,mul_one]
    exact (prop5d_complementary_sine_model x hx).1.symm
  have hh := ExampleProofs.analytic_ode_propagation H P hP
    (ExampleProofs.normalizedInverse_normal _) (prop5d_inverse_complex_ode x hb)
    0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) g hg hinit.1 hval depth
  have hH : AnalyticAt ℂ H (-Complex.I*depth) := by simpa only [zero_add] using hh.1
  have hvalue : H (-Complex.I*depth)= -Complex.I*(Real.sin (oneSiteAngle m depth):ℂ) := by
    simpa only [zero_add] using congrArg Prod.fst hh.2
  have hsin : 0<Real.sin (oneSiteAngle m depth) := by
    by_cases he : depth=Kperp x
    · rw [he]
      change 0<Real.sin (oneSiteAngle m (K m))
      rw [(prop5d_complementary_quarter m (abs_lt.mpr hm)).2,Real.sin_pi_div_two]
      norm_num
    · have hv : depth∈Ioo 0 (K m) := ⟨hd,lt_of_le_of_ne hK he⟩
      have ha := prop5d_angle_quarter_interval m hm depth hv
      exact Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hne : H (-Complex.I*depth)≠0 := by
    rw [hvalue]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin.ne')
  have hrecover := ExampleProofs.normalizedInverse_recover (jacobiCS x) (prop5d_cs_spec x hb).1
    (prop5d_cs_spec x hb).2.1 (-Complex.I*depth) hH hne
  rw [hrecover.2]
  change (H (-Complex.I*depth))⁻¹=_
  rw [hvalue]
  simp only [_root_.mul_inv_rev,inv_neg,Complex.inv_I,neg_neg,div_eq_mul_inv]
  ring

/-- Example 7.4: the finite descent limit makes the imaginary quarter point analytic. -/
theorem prop5d_quarter_analytic (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    AnalyticAt ℂ (jacobiCS x) (-Complex.I*Kperp x) := by
  let m := Real.sqrt (1-x^2)
  have hx2 : x^2<1 := (sq_lt_one_iff_abs_lt_one x).mpr hx.2
  have hm2 : m^2=1-x^2 := Real.sq_sqrt (by linarith)
  have hm : |m|<1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    have hh : 0<x^2 := sq_pos_of_ne_zero (abs_pos.mp hx.1)
    nlinarith
  have hK : 0<Kperp x := (prop5d_complementary_quarter m hm).1
  have hangle : oneSiteAngle m (Kperp x)=Real.pi/2 := (prop5d_complementary_quarter m hm).2
  have hvalue : jacobiCS x (-Complex.I*Kperp x)=Complex.I := by
    have hh := prop5d_imaginary_descent x (Kperp x) hx hK le_rfl
    change jacobiCS x (-Complex.I*Kperp x)=Complex.I/(Real.sin (oneSiteAngle m (Kperp x)):ℂ) at hh
    simpa only [hangle,Real.sin_pi_div_two,Complex.ofReal_one,div_one] using
      hh
  have hθ : HasDerivAt (oneSiteAngle m) (delta m (oneSiteAngle m (Kperp x))) (Kperp x) :=
    (ExampleProofs.inverse_elliptic_time m hm).2 _
  have hsin : HasDerivAt (fun d => Real.sin (oneSiteAngle m d)) 0 (Kperp x) := by
    convert! (Real.hasDerivAt_sin _).comp _ hθ using 1 <;> simp [hangle]
  have hmodel : HasDerivAt
      (fun d : ℝ => Complex.I/(Real.sin (oneSiteAngle m d):ℂ)) 0 (Kperp x) := by
    convert! (hasDerivAt_const (Kperp x) Complex.I).div hsin.ofReal_comp
      (by simp [hangle]) using 1 <;> simp [hangle]
  have heq : (fun d : ℝ => jacobiCS x (-Complex.I*d)) =ᶠ[𝓝[<] (Kperp x)]
      (fun d => Complex.I/(Real.sin (oneSiteAngle m d):ℂ)) := by
    filter_upwards [(eventually_gt_nhds hK).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d hd hlt
    exact prop5d_imaginary_descent x d hx hd hlt.le
  have hfinite : Tendsto (fun d : ℝ => ‖jacobiCS x (-Complex.I*d)‖)
      (𝓝[<] (Kperp x)) (𝓝 ‖Complex.I/(Real.sin (oneSiteAngle m (Kperp x)):ℂ)‖) :=
    (hmodel.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.congr'
      (by filter_upwards [heq] with d hh; exact congrArg norm hh.symm)
  have hray : Tendsto (fun d : ℝ => -Complex.I*d) (𝓝[<] (Kperp x))
      (𝓝[≠] (-Complex.I*Kperp x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp only [mem_compl_iff,mem_singleton_iff]
    intro hh
    have hc : (d:ℂ)=(Kperp x:ℂ) := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hh
    exact hd.ne (Complex.ofReal_injective hc)
  have hb : x∈band := abs_lt.mp hx.2
  have hcs : IsJacobiCS x (jacobiCS x) := by
    simpa only [jacobiCS,dif_pos hb] using Classical.choose_spec (exists_jacobi_cs x hb)
  have han : AnalyticAt ℂ (jacobiCS x) (-Complex.I*Kperp x) := by
    rcases hcs.2.1 _ with h | h
    · exact h
    · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinite (h.comp hray))
  exact han

theorem prop5d_quarter_data (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    jacobiCS x (-Complex.I*Kperp x) = Complex.I ∧
      deriv (jacobiCS x) (-Complex.I*Kperp x) = 0 := by 
  let m := Real.sqrt (1-x^2)
  have hx2 : x^2<1 := (sq_lt_one_iff_abs_lt_one x).mpr hx.2
  have hm2 : m^2=1-x^2 := Real.sq_sqrt (by linarith)
  have hm : |m|<1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    have hh : 0<x^2 := sq_pos_of_ne_zero (abs_pos.mp hx.1)
    nlinarith
  have hK : 0<Kperp x := (prop5d_complementary_quarter m hm).1
  have hangle : oneSiteAngle m (Kperp x)=Real.pi/2 := (prop5d_complementary_quarter m hm).2
  have hvalue : jacobiCS x (-Complex.I*Kperp x)=Complex.I := by
    have hh := prop5d_imaginary_descent x (Kperp x) hx hK le_rfl
    change jacobiCS x (-Complex.I*Kperp x)=Complex.I/(Real.sin (oneSiteAngle m (Kperp x)):ℂ) at hh
    simpa only [hangle,Real.sin_pi_div_two,Complex.ofReal_one,div_one] using
      hh
  refine ⟨hvalue,?_⟩
  have hθ : HasDerivAt (oneSiteAngle m) (delta m (oneSiteAngle m (Kperp x))) (Kperp x) :=
    (ExampleProofs.inverse_elliptic_time m hm).2 _
  have hsin : HasDerivAt (fun d => Real.sin (oneSiteAngle m d)) 0 (Kperp x) := by
    convert! (Real.hasDerivAt_sin _).comp _ hθ using 1 <;> simp [hangle]
  have hmodel : HasDerivAt
      (fun d : ℝ => Complex.I/(Real.sin (oneSiteAngle m d):ℂ)) 0 (Kperp x) := by
    convert! (hasDerivAt_const (Kperp x) Complex.I).div hsin.ofReal_comp
      (by simp [hangle]) using 1 <;> simp [hangle]
  have heq : (fun d : ℝ => jacobiCS x (-Complex.I*d)) =ᶠ[𝓝[<] (Kperp x)]
      (fun d => Complex.I/(Real.sin (oneSiteAngle m d):ℂ)) := by
    filter_upwards [(eventually_gt_nhds hK).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d hd hlt
    exact prop5d_imaginary_descent x d hx hd hlt.le
  have hfinite : Tendsto (fun d : ℝ => ‖jacobiCS x (-Complex.I*d)‖)
      (𝓝[<] (Kperp x)) (𝓝 ‖Complex.I/(Real.sin (oneSiteAngle m (Kperp x)):ℂ)‖) :=
    (hmodel.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.congr'
      (by filter_upwards [heq] with d hh; exact congrArg norm hh.symm)
  have hray : Tendsto (fun d : ℝ => -Complex.I*d) (𝓝[<] (Kperp x))
      (𝓝[≠] (-Complex.I*Kperp x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp only [mem_compl_iff,mem_singleton_iff]
    intro hh
    have hc : (d:ℂ)=(Kperp x:ℂ) := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hh
    exact hd.ne (Complex.ofReal_injective hc)
  have hb : x∈band := abs_lt.mp hx.2
  have hcs : IsJacobiCS x (jacobiCS x) := by
    simpa only [jacobiCS,dif_pos hb] using Classical.choose_spec (exists_jacobi_cs x hb)
  have han : AnalyticAt ℂ (jacobiCS x) (-Complex.I*Kperp x) := by
    rcases hcs.2.1 _ with h | h
    · exact h
    · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinite (h.comp hray))
  have hline : HasDerivAt (fun d : ℝ => jacobiCS x (-Complex.I*d))
      (deriv (jacobiCS x) (-Complex.I*Kperp x)*(-Complex.I)) (Kperp x) := by
    have hh := (han.differentiableAt.hasDerivAt.comp (Kperp x:ℂ)
      (hasDerivAt_id (Kperp x:ℂ) |>.const_mul (-Complex.I))).comp_ofReal
    convert! hh using 1 <;> simp only [Function.comp_apply,mul_one]
  have heq' : (fun d : ℝ => jacobiCS x (-Complex.I*d)) =ᶠ[𝓝[Iic (Kperp x)] (Kperp x)]
      (fun d => Complex.I/(Real.sin (oneSiteAngle m d):ℂ)) := by
    filter_upwards [(eventually_gt_nhds hK).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with d hd hle
    exact prop5d_imaginary_descent x d hx hd hle
  have hmatch := hline.hasDerivWithinAt.congr_of_eventuallyEq heq'.symm
      (by simpa only [hangle,Real.sin_pi_div_two,Complex.ofReal_one,div_one] using hvalue.symm)
  have hzero := (uniqueDiffWithinAt_Iic (Kperp x)).eq_deriv (Iic (Kperp x)) hmatch
    hmodel.hasDerivWithinAt
  exact (mul_eq_zero.mp hzero).resolve_right (neg_ne_zero.mpr Complex.I_ne_zero)

theorem prop5d_shift (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (v : ℝ) :
    halfComplexU x ((v:ℂ)-Complex.I*Kperp x) = Complex.I*(halfTimeA x v : ℂ) := by 
  have hb : x∈band := abs_lt.mp hx.2
  let P : ℂ→ℂ := fun a => 2*a^3+((2-x^2:ℝ):ℂ)*a
  let g : ℝ → (ℂ × ℂ) := fun a =>
    (Complex.I*(delta x (oneSiteAngle x a):ℂ),
      -Complex.I*(x^2*Real.sin (oneSiteAngle x a)*Real.cos (oneSiteAngle x a):ℝ))
  have hP : ContDiff ℝ 1 P := by dsimp [P]; fun_prop
  have hg : ∀ a, HasDerivAt g ((g a).2,(1:ℂ)^2*P (g a).1) a := by
    intro a
    simpa only [one_pow,one_mul] using (prop5d_shift_model x hb).2 a
  have hinit : AnalyticAt ℂ (jacobiCS x) (-Complex.I*Kperp x) := prop5d_quarter_analytic x hx
  have hval : (jacobiCS x (-Complex.I*Kperp x),(1:ℂ)*deriv (jacobiCS x) (-Complex.I*Kperp x))=g 0 := by
    rw [(prop5d_quarter_data x hx).1,(prop5d_quarter_data x hx).2,mul_zero]
    exact (prop5d_shift_model x hb).1.symm
  have hh := ExampleProofs.analytic_ode_propagation (jacobiCS x) P hP (prop5d_cs_spec x hb).2.1
    (prop5d_cs_ode_at_regular x hb) (-Complex.I*Kperp x) 1 one_ne_zero g hg hinit hval v
  have hcs : jacobiCS x ((v:ℂ)-Complex.I*Kperp x)=Complex.I*(delta x (oneSiteAngle x v):ℂ) := by
    rw [show (v:ℂ)-Complex.I*Kperp x=(-Complex.I*Kperp x)+(1:ℂ)*v by ring]
    exact congrArg Prod.fst hh.2
  dsimp [halfComplexU,halfTimeA,jacobiDn]
  rw [hcs]
  push_cast
  ring

/-- Example 7.4: substituting the incident ratio into the tick quartic. -/
theorem prop5d_input_quartic (x ψ α : ℝ) (hx : x ∈ band)
    (hα : ((halfA x ψ)⁻¹-halfA x ψ)*Real.sin α =
      x*Real.cos ψ/Real.sqrt (1+x)) :
    x = 1-halfA x ψ^2+((halfA x ψ)⁻¹-halfA x ψ)^2*Real.sin α^2 := by
  have ha : 0 < Real.sqrt (1+x) := Real.sqrt_pos.mpr (by linarith [hx.1])
  have ha2 := Real.sq_sqrt (show 0 ≤ 1+x by linarith [hx.1])
  have hd2 : delta x ψ^2 = 1-x^2*Real.sin ψ^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ExampleProofs.delta_positive x (abs_lt.mpr hx) ψ)).le
  rw [← mul_pow, hα]
  dsimp [halfA]
  field_simp [ha.ne']
  nlinarith [congrArg (fun t : ℝ => x^2*t) (Real.sin_sq_add_cos_sq ψ)]
theorem prop5e_height (x : ℝ) (hx : x ∈ band) :
    weightedHeight halfFlux x = Real.sqrt (1-x) := by
  rw [weightedHeight, prop5a_density x hx.1]
  have hs : Real.sqrt (1+x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith [hx.1]))
  rw [show 1-x^2 = (1-x)*(1+x) by ring,
    Real.sqrt_mul (show 0 ≤ 1-x by linarith [hx.2])]
  simp [halfHeight, mul_assoc, hs]

/-- Example 9.3: the exterior density folded into (0,1). -/
theorem prop5e_continuous_density (lam : ℝ) :
    foldDensity halfFlux lam = halfFoldContinuous lam := by
  by_cases hl : 0 < |lam| ∧ |lam| < 1
  · by_cases hp : 0 < lam
    · have hlt : lam < 1 := by simpa [abs_of_pos hp] using hl.2
      have hband : -1 < 1/lam := by
        have := one_div_pos.mpr hp
        linarith
      rw [foldDensity, if_pos hl, prop5a_density (1/lam) hband,
        halfFoldContinuous, if_pos ⟨hp,hlt⟩]
      have hplus : 0 < 1+lam := by linarith
      have hminus : 0 < 1-lam := by linarith
      have hs := Real.sq_sqrt hplus.le
      rw [halfHeight, show 1+1/lam = (1+lam)/lam by field_simp; ring,
        Real.sqrt_div hplus.le, show 1-lam^2 = (1-lam)*(1+lam) by ring,
        Real.sqrt_mul hminus.le]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hp).ne',
        (Real.sqrt_pos.mpr hplus).ne', (Real.sqrt_pos.mpr hminus).ne']
      nlinarith
    · have hn : lam < 0 := by
        have := (abs_pos.mp hl.1)
        exact lt_of_le_of_ne (le_of_not_gt hp) this
      have hlo : -1 < lam := (abs_lt.mp hl.2).1
      have hi : 1/lam < -1 := (div_lt_iff_of_neg hn).mpr (by linarith)
      rw [foldDensity, if_pos hl, halfFoldContinuous, if_neg (by tauto)]
      have hg : g halfFlux lam⁻¹=0 := by simpa only [one_div] using prop5a_below (1/lam) hi
      rw [one_div, hg]
      simp
  · have hn : ¬(0 < lam ∧ lam < 1) := by
      rintro ⟨hp,hlt⟩
      exact hl (by simpa [abs_of_pos hp] using And.intro hp hlt)
    rw [foldDensity, if_neg hl, halfFoldContinuous, if_neg hn]

/-- Example 9.3: the two weighted endpoint heights determine the atom. -/
theorem prop5e_endpoint_heights :
    edgeHeight halfFlux false = Real.sqrt 2 ∧ edgeHeight halfFlux true = 0 := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (1-x)) := by fun_prop
  have hl : Tendsto (weightedHeight halfFlux) (𝓝[>] (-1:ℝ)) (𝓝 (Real.sqrt 2)) := by
    have hh := (hc.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
    norm_num only [sub_neg_eq_add, show (1:ℝ)+1=2 by norm_num] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<1 by norm_num))] with x hx hx'
    exact (prop5e_height x ⟨hx,hx'⟩).symm
  have hu : Tendsto (weightedHeight halfFlux) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have hh := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    norm_num only [sub_self, Real.sqrt_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1:ℝ)<1 by norm_num))] with x hx hx'
    exact (prop5e_height x ⟨hx',hx⟩).symm
  exact ⟨hl.limUnder_eq, hu.limUnder_eq⟩

theorem prop5e_fold : fold halfFlux = densityMeasure halfFoldContinuous +
    ENNReal.ofReal ((Real.sqrt 2)⁻¹) • Measure.dirac (-1) := by
  have he : foldDensity halfFlux = halfFoldContinuous := funext prop5e_continuous_density
  have hs : Real.sqrt 2/2 = (Real.sqrt 2)⁻¹ := by
    have hh := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    field_simp
    nlinarith
  rw [fold, he, prop5e_endpoint_heights.1, prop5e_endpoint_heights.2, hs]
  simp
/-- Example 9.3: the closed spectrum is the interval displayed in the example. -/
theorem prop5e_spectral_interval :
    fullSpectrum halfFlux = Icc (-2*Real.sqrt 2) (2*Real.sqrt 2) := by
  rw [prop1_spectrum]
  ext E
  simp only [Set.mem_setOf_eq, Set.mem_Icc, prop5a_polynomial,
    eval_sub, eval_pow, eval_X, eval_C, abs_le]
  have hs : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2:ℝ)
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> nlinarith [sq_nonneg (E+2*Real.sqrt 2), sq_nonneg (E-2*Real.sqrt 2)]
  · rintro ⟨hl, hu⟩
    constructor
    · nlinarith [sq_nonneg E]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Example 9.3: multiply the length of that interval by its denominator. -/
theorem prop5e_bandwidth : bandwidth halfFlux = 8*Real.sqrt 2 := by
  rw [bandwidth, spectralLength, prop5e_spectral_interval, Real.volume_Icc]
  have hp : 0 ≤ 2*Real.sqrt 2-(-2*Real.sqrt 2) := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  rw [ENNReal.toReal_ofReal hp]
  change (2:ℝ)*(2*Real.sqrt 2-(-2*Real.sqrt 2))=8*Real.sqrt 2
  ring

/-! Example 8.4: the one-third flux. -/
theorem third_polynomial : P thirdFlux = Polynomial.X*(Polynomial.X^2-Polynomial.C 6) := by
  have hc : chord thirdFlux 1 * chord thirdFlux 2 = 3 := by
    simpa [thirdFlux, Finset.prod_range_succ] using prop1_chord_product thirdFlux
  have hr : chord thirdFlux 1 = chord thirdFlux 2 := by
    simpa [thirdFlux] using prop1_chord_reflection thirdFlux 1 (by decide) (by decide)
  apply Polynomial.funext
  intro E
  rw [P, Matrix.eval_charpoly]
  unfold thirdFlux at hc hr ⊢
  rw [Matrix.det_fin_three]
  norm_num [openPath, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hr] at hc ⊢
  linear_combination -2*E*hc
theorem third_end_weights : rootWeight thirdFlux 0 = 1/2 ∧
    rootWeight thirdFlux (Real.sqrt 6) = 1/4 ∧ rootWeight thirdFlux (-Real.sqrt 6) = 1/4 := by
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hp (e : ℝ) : (P thirdFlux).derivative.eval e = 3*e^2-6 := by
    rw [third_polynomial]
    simp
    ring
  simp only [rootWeight, hp]
  norm_num [show thirdFlux.q=3 from rfl, hs]
theorem third_balanced_level (u : ℂ) (hu : u ≠ 0) :
    D thirdFlux u (zOdd thirdFlux) = 6*r u-r u^3 := by
  have hzodd : zOdd thirdFlux = (omega thirdFlux)⁻¹ := by
    norm_num [zOdd, thirdFlux]
  rw [hzodd]
  change (ordered (fun j => rowOver (omega thirdFlux) u (omega thirdFlux)⁻¹ (-1) j) 3).trace =
    6*(u+u⁻¹)-(u+u⁻¹)^3
  exact ExampleProofs.three_balanced_trace (omega thirdFlux) u (omega_primitive thirdFlux) hu
theorem third_finite_share (u : ℂ) (x : ℝ) (hu : u ≠ 0) (hx : x ≠ 0)
    (hlevel : D thirdFlux u (zOdd thirdFlux) = 4*x) :
    r u/(2*x) = 2/(6-r u^2) := by
  rw [third_balanced_level u hu] at hlevel
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hd : 6-r u^2 ≠ 0 := by
    intro h
    have hz : 6*r u-r u^3 = 0 := by linear_combination r u*h
    rw [hz] at hlevel
    have : (x : ℂ) = 0 := by linear_combination -(1/4:ℂ)*hlevel
    exact hxC this
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hxC) hd).mpr
  linear_combination hlevel

/-- §8: the finite-level formula tends to the positive balanced linear share. -/
theorem third_balanced_share_limit (u : ℝ → ℂ)
    (hu : Tendsto u (𝓝[≠] (0:ℝ)) (𝓝 Complex.I))
    (hlevel : ∀ᶠ x in 𝓝[≠] (0:ℝ), D thirdFlux (u x) (zOdd thirdFlux) = 4*x) :
    Tendsto (fun x => r (u x)/(2*x)) (𝓝[≠] (0:ℝ)) (𝓝 (1/3:ℂ)) := by
  have hr : Tendsto (fun x => r (u x)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℂ)) := by
    convert hu.add (hu.inv₀ Complex.I_ne_zero) using 1 <;> norm_num [r]
  have hh : Tendsto (fun x => (2:ℂ)/(6-r (u x)^2))
      (𝓝[≠] (0:ℝ)) (𝓝 (1/3:ℂ)) := by
    convert tendsto_const_nhds.div (tendsto_const_nhds.sub (hr.pow 2))
      (by norm_num : (6:ℂ)-0^2 ≠ 0) using 1 <;> norm_num
  apply hh.congr'
  filter_upwards [hlevel, hu.eventually (eventually_ne_nhds Complex.I_ne_zero),
    self_mem_nhdsWithin] with x hx hux hxx
  have hx0 : x ≠ 0 := by simpa using hxx
  exact (third_finite_share (u x) x hux hx0 hx).symm

end HarperSquare
