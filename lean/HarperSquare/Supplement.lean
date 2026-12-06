import HarperSquare.MainSteps.ReferenceEndpoint
import HarperSquare.MainSteps.EdgeEnvelope
import HarperSquare.Interfaces
import HarperSquare.WalkSteps.Polarisation
import HarperSquare.WalkSteps.LayerHilbertBridge
import HarperSquare.WalkSteps.ScanOperator
import HarperSquare.WalkSteps.ScanHilbert
import HarperSquare.PreprintHilbert
import HarperSquare.ProveSiteRes.Operator
import HarperSquare.ProveSiteRes.SpectralPushforward
import HarperSquare.ProveSiteRes.OrdinaryBoundary
import HarperSquare.EllipticTools
import HarperSquare.EnergyFull
import HarperSquare.StopProofs.SplitStep
import HarperSquare.StopProofs.TransferCalculus
import HarperSquare.StopProofs.Relabelling
import HarperSquare.StopProofs.RootSums
import HarperSquare.Clock
import HarperSquare.FoldProofs.ScanAnalysis
import HarperSquare.FoldProofs.ScanBalance
import HarperSquare.FoldProofs.LogHarmonics
import HarperSquare.FoldProofs.KernelHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import HarperSquare.FoldProofs.ReciprocalTest
import Mathlib.MeasureTheory.Integral.Prod
import HarperSquare.FoldProofs.PolynomialL1
import Mathlib.MeasureTheory.Measure.OpenPos
import HarperSquare.Layers
import HarperSquare.FoldProofs.ScanAverageSetup
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Polynomial

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-! Additional assertions of the preprint, including the layered walk
and the Hamiltonian elapsed-time identities in §§3.1–3.2. -/
abbrev LayerAmplitudes (f : Flux) := ℤ → (Bool × Fin f.q) → ℂ
def Z (f : Flux) : Module.End ℂ (LayerAmplitudes f) where
  toFun v n := v (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def projectionPlus (f : Flux) (a : Block f) := (1/2:ℂ) • (1+swap f a)
def projectionMinus (f : Flux) (a : Block f) := (1/2:ℂ) • (1-swap f a)

/-- §3.1: the two polarisations are complementary orthogonal projectors. -/
theorem prop3_polarisation_projectors (f : Flux) (A : Block f)
    (hA : A.conjTranspose*A=1) :
    (projectionPlus f A).conjTranspose=projectionPlus f A ∧
    (projectionMinus f A).conjTranspose=projectionMinus f A ∧
    projectionPlus f A*projectionPlus f A=projectionPlus f A ∧
    projectionMinus f A*projectionMinus f A=projectionMinus f A ∧
    projectionPlus f A*projectionMinus f A=0 ∧
    projectionMinus f A*projectionPlus f A=0 ∧
    projectionPlus f A+projectionMinus f A=1 ∧
    swap f A*projectionPlus f A=projectionPlus f A ∧
    swap f A*projectionMinus f A= -projectionMinus f A := by
  exact WalkSteps.polarisation_algebra (swap f A) (StopProofs.swap_hermitian f A)
    (StopProofs.swap_square f A (mul_eq_one_comm.mp hA) hA)
def splitStepSymbol (f : Flux) (a b k : ℝ) :=
  (projectionPlus f (blockU f a) + phase (-k) • projectionMinus f (blockU f a)) *
    (projectionMinus f (blockV f b) + phase k • projectionPlus f (blockV f b)) *
    (-Complex.I) • swap f 1

/-- Inverse of the actual layer translation, not a supplied phase. -/
def Zinv (f : Flux) : Module.End ℂ (LayerAmplitudes f) where
  toFun v n := v (n-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def liftLayer (f : Flux) (A : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) :
    Module.End ℂ (LayerAmplitudes f) where
  toFun v n := A.mulVec (v n)
  map_add' v w := by ext n i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext n i; simp [Matrix.mulVec_smul]
/-- §3.1: the selective-translation formula on formal amplitudes.
The Hilbert realization is exposed by prop3_layer_walk_hilbert below. -/
def layerWalk (f : Flux) (a b : ℝ) : Module.End ℂ (LayerAmplitudes f) :=
  (liftLayer f (projectionPlus f (blockU f a)) +
    Zinv f * liftLayer f (projectionMinus f (blockU f a))) *
  (liftLayer f (projectionMinus f (blockV f b)) +
    Z f * liftLayer f (projectionPlus f (blockV f b))) *
  liftLayer f ((-Complex.I) • swap f 1)
def layerFourierWave (f : Flux) (k : ℝ) (v : EndVector f) : LayerAmplitudes f :=
  fun n => phase ((n : ℝ)*k) • v
/-- §3.1: the two layer translations are mutual inverses. -/
theorem layer_translations_inverse (f : Flux) : Z f * Zinv f = 1 ∧ Zinv f * Z f = 1 := by
  constructor <;> ext v n i <;> simp [Z, Zinv]
theorem layer_phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]
theorem layer_fourier_translation (f : Flux) (k : ℝ) (v : EndVector f) :
    Z f (layerFourierWave f k v) = phase k • layerFourierWave f k v ∧
    Zinv f (layerFourierWave f k v) = phase (-k) • layerFourierWave f k v := by
  constructor
  · ext n i
    change phase (((n+1 : ℤ) : ℝ)*k)*v i = phase k*(phase ((n : ℝ)*k)*v i)
    have h : ((n+1 : ℤ) : ℝ)*k = k+(n : ℝ)*k := by push_cast; ring
    rw [h, layer_phase_add, mul_assoc]
  · ext n i
    change phase (((n-1 : ℤ) : ℝ)*k)*v i = phase (-k)*(phase ((n : ℝ)*k)*v i)
    have h : ((n-1 : ℤ) : ℝ)*k = -k+(n : ℝ)*k := by push_cast; ring
    rw [h, layer_phase_add, mul_assoc]
theorem layer_fourier_add (f : Flux) (k : ℝ) (v w : EndVector f) :
    layerFourierWave f k (v+w) = layerFourierWave f k v + layerFourierWave f k w := by
  ext n i
  simp [layerFourierWave, mul_add]
theorem layer_fourier_smul (f : Flux) (k : ℝ) (c : ℂ) (v : EndVector f) :
    layerFourierWave f k (c • v) = c • layerFourierWave f k v := by
  ext n i
  simp [layerFourierWave, mul_left_comm]
theorem liftLayer_fourier (f : Flux) (k : ℝ)
    (A : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) (v : EndVector f) :
    liftLayer f A (layerFourierWave f k v) = layerFourierWave f k (A.mulVec v) := by
  ext n i
  simp [liftLayer, layerFourierWave, Matrix.mulVec_smul]
theorem layer_east_fourier (f : Flux) (a k : ℝ) (v : EndVector f) :
    (liftLayer f (projectionPlus f (blockU f a)) +
      Zinv f * liftLayer f (projectionMinus f (blockU f a))) (layerFourierWave f k v) =
    layerFourierWave f k
      ((projectionPlus f (blockU f a) + phase (-k) • projectionMinus f (blockU f a)).mulVec v) := by
  simp only [LinearMap.add_apply, Module.End.mul_apply, liftLayer_fourier,
    (layer_fourier_translation f k _).2, Matrix.add_mulVec, Matrix.smul_mulVec,
    layer_fourier_add, layer_fourier_smul]
theorem layer_north_fourier (f : Flux) (b k : ℝ) (v : EndVector f) :
    (liftLayer f (projectionMinus f (blockV f b)) +
      Z f * liftLayer f (projectionPlus f (blockV f b))) (layerFourierWave f k v) =
    layerFourierWave f k
      ((projectionMinus f (blockV f b) + phase k • projectionPlus f (blockV f b)).mulVec v) := by
  simp only [LinearMap.add_apply, Module.End.mul_apply, liftLayer_fourier,
    (layer_fourier_translation f k _).1, Matrix.add_mulVec, Matrix.smul_mulVec,
    layer_fourier_add, layer_fourier_smul]
theorem layer_walk_symbol (f : Flux) (a b k : ℝ) (v : EndVector f) :
    layerWalk f a b (layerFourierWave f k v) =
      layerFourierWave f k ((splitStepSymbol f a b k).mulVec v) := by
  simp only [layerWalk, Module.End.mul_apply, liftLayer_fourier,
    layer_north_fourier, layer_east_fourier, splitStepSymbol, Matrix.mulVec_mulVec, mul_assoc]
theorem prop3_split_step (f : Flux) (a b k : ℝ) :
    splitStepSymbol f a b k = tick f a b k := by
  unfold splitStepSymbol projectionPlus projectionMinus
  rw [StopProofs.east_split, StopProofs.north_split]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp : phase (k/2)*phase (-k/2)=1 := by
    rw [mul_comm]
    exact StopProofs.half_phase_cancel k
  rw [hp, mul_one]
  simp only [tick, Matrix.mul_smul]
theorem prop3_layer_fourier (f : Flux) (a b k : ℝ) (v : EndVector f) :
    layerWalk f a b (layerFourierWave f k v) =
      layerFourierWave f k ((tick f a b k).mulVec v) := by
  rw [layer_walk_symbol, prop3_split_step]

/-- §3.1: the finite magnetic-cell layered walk on ℓ²(ℤ;ℂ^(2q)).
The inverse translations and orthogonal polarizations make each step unitary.
Its coordinate action is layerWalk, whose Fourier symbol is the given tick. -/
theorem prop3_layer_walk_hilbert (f : Flux) (a b : ℝ) :
    (∃ T : WalkSteps.StackedState f ≃ₗᵢ[ℂ] WalkSteps.StackedState f,
      (∀ ψ n i, T ψ n i=ψ (n+1) i) ∧
      (∀ ψ n i, T.symm ψ n i=ψ (n-1) i)) ∧
    ∃ W : WalkSteps.StackedState f ≃ₗᵢ[ℂ] WalkSteps.StackedState f,
      (∀ ψ n i, W ψ n i=layerWalk f a b (WalkSteps.stackedCoordinates ψ) n i) ∧
      (∀ ψ φ, inner ℂ (W ψ) (W φ)=inner ℂ ψ φ) ∧
      Function.Surjective W ∧
      (∀ k v, layerWalk f a b (layerFourierWave f k v)=
        layerFourierWave f k ((tick f a b k).mulVec v)) := by
  have hF (A : WalkSteps.CellMatrix f) :
      WalkSteps.StackedRealizes (WalkSteps.fiberMatrix f A) (liftLayer f A) := by
    intro ψ n i
    exact WalkSteps.fiberMatrix_coord f A ψ n i
  have hZ : WalkSteps.StackedRealizes (WalkSteps.layerShift f 1) (Z f) := by
    intro ψ n i
    rfl
  have hZi : WalkSteps.StackedRealizes (WalkSteps.layerShift f (-1)) (Zinv f) := by
    intro ψ n i
    change ψ (n+(-1)) i=ψ (n-1) i
    rw [sub_eq_add_neg]
  have hE : WalkSteps.StackedRealizes (WalkSteps.hilbertEastStep f a)
      (liftLayer f (projectionPlus f (blockU f a))+
        Zinv f*liftLayer f (projectionMinus f (blockU f a))) :=
    WalkSteps.stacked_realizes_add (hF _)
      (WalkSteps.stacked_realizes_mul hZi (hF _))
  have hN : WalkSteps.StackedRealizes (WalkSteps.hilbertNorthStep f b)
      (liftLayer f (projectionMinus f (blockV f b))+
        Z f*liftLayer f (projectionPlus f (blockV f b))) := by
    change WalkSteps.StackedRealizes
      (WalkSteps.fiberMatrix f (WalkSteps.plusMatrix (-swap f (blockV f b)))+
        WalkSteps.layerShift f 1*WalkSteps.fiberMatrix f (WalkSteps.minusMatrix (-swap f (blockV f b)))) _
    simp only [WalkSteps.plusMatrix,WalkSteps.minusMatrix,sub_neg_eq_add,← sub_eq_add_neg]
    exact WalkSteps.stacked_realizes_add (hF _)
      (WalkSteps.stacked_realizes_mul hZ (hF _))
  have hW : WalkSteps.StackedRealizes (WalkSteps.hilbertLayerTick f a b) (layerWalk f a b) :=
    WalkSteps.stacked_realizes_mul (WalkSteps.stacked_realizes_mul hE hN) (hF _)
  refine ⟨⟨WalkSteps.layerShiftEquiv f 1,?_,?_⟩,
    WalkSteps.layeredWalkEquiv f a b,?_,?_,?_,?_⟩
  · intro ψ n i
    rfl
  · intro ψ n i
    change ψ (n+(-1)) i=ψ (n-1) i
    rw [sub_eq_add_neg]
  · exact hW
  · exact (WalkSteps.layeredWalkEquiv f a b).inner_map_map
  · exact (WalkSteps.layeredWalkEquiv f a b).surjective
  · exact fun k v => prop3_layer_fourier f a b k v

/-- §3.2 after (3.3): B is the real displacement matrix element
of the translation-invariant scalar scan operator in the layer Fourier representation. -/
theorem prop3_scan_layer_operator (f : Flux) (t : ℝ) (ht : |t|<4) :
    (∀ j : ℤ, WalkSteps.scanLayerOperator f t ht * WalkSteps.scalarLayerShift j =
      WalkSteps.scalarLayerShift j * WalkSteps.scanLayerOperator f t ht) ∧
    (∀ i j : ℤ,
      fourierCoeff (WalkSteps.scanLayerOperator f t ht (fourier j)) i = B f (i-j) t) ∧
    (∀ ℓ : ℤ, (B f ℓ t).im=0) := by
  exact ⟨WalkSteps.scan_operator_translation f t ht,
    WalkSteps.scan_operator_matrix_element f t ht, fun ℓ => prop7_fourier_real f ℓ t ht⟩

/-- §3.2 after (3.3): the actual bounded scalar scan operator on
square-summable layers commutes with translations and has displacement matrix elements B. -/
theorem prop3_scan_hilbert_operator (f : Flux) (t : ℝ) (ht : |t|<4) :
    (∀ j : ℤ, WalkSteps.layerBasisVector j=lp.single 2 j (1:ℂ)) ∧
    (∀ ℓ j : ℤ, WalkSteps.hilbertLayerShift ℓ (WalkSteps.layerBasisVector j)=
      WalkSteps.layerBasisVector (ℓ+j)) ∧
    (∀ j : ℤ, (WalkSteps.scanHilbertOperator f t ht).comp (WalkSteps.hilbertLayerShift j)=
      (WalkSteps.hilbertLayerShift j).comp (WalkSteps.scanHilbertOperator f t ht)) ∧
    (∀ i j : ℤ, inner ℂ (WalkSteps.layerBasisVector i)
      (WalkSteps.scanHilbertOperator f t ht (WalkSteps.layerBasisVector j))=B f (i-j) t) := by
  exact ⟨WalkSteps.layerBasisVector_delta,WalkSteps.hilbertLayerShift_basis,
    WalkSteps.scanHilbert_translation f t ht, WalkSteps.scanHilbert_matrix f t ht⟩

def fullU (f : Flux) (a : ℝ) : Matrix (Fin f.q × Fin f.q) (Fin f.q × Fin f.q) ℂ :=
  fun j m => if j.2 = m.2 then blockU f a j.1 m.1 else 0
def fullV (f : Flux) (b : ℝ) : Matrix (Fin f.q × Fin f.q) (Fin f.q × Fin f.q) ℂ :=
  fun j m => if j.1 = m.1 then omega f^j.1.val * blockU f b j.2 m.2 else 0
def fullBlock (f : Flux) (a b : ℝ) :=
  fullU f a + fullV f b + (fullU f a).conjTranspose + (fullV f b).conjTranspose

theorem fullU_tensor (f : Flux) (a : ℝ) :
    fullU f a=Matrix.kronecker (blockU f a) (1 : Block f) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k=l <;> simp [fullU, Matrix.kronecker_apply, h]

theorem fullV_tensor (f : Flux) (b : ℝ) :
    fullV f b=Matrix.kronecker (northClock f) (blockU f b) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i=j <;> simp [fullV, northClock, Matrix.kronecker_apply, diagonal_apply, h]

/-- Section 2 setup: Fourier splitting and magnetic-translation
conjugacies give the repeated q-block characteristic polynomial. -/
theorem prop1_full_determinant (f : Flux) (a b : ℝ) :
    (fullBlock f a b).charpoly = ((Hblock f a (b/f.q)).charpoly)^f.q := by
  rw [fullBlock, fullU_tensor, fullV_tensor]
  exact energy_full_determinant f a b

def magneticTranslation (f : Flux) : Module.End ℂ Amplitudes where
  toFun v s := omega f^s.2 * v (s.1+1,s.2)
  map_add' _ _ := by ext s; exact mul_add _ _ _
  map_smul' _ _ := by ext s; exact mul_left_comm _ _ _
theorem prop1_translation (f : Flux) :
    magneticTranslation f * squareHarper f = squareHarper f * magneticTranslation f := by
  ext v s
  simp [squareHarper, magneticTranslation, east, west, north, south,
    Module.End.mul_apply, zpow_add₀ (omega_ne_zero f), zpow_sub₀ (omega_ne_zero f)]
  ring

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_int_mul (a : ℝ) (n : ℤ) : phase (a*n) = phase a^n := by
  unfold phase
  push_cast
  rw [mul_right_comm, mul_comm _ (n:ℂ), Complex.exp_int_mul]

/-- A north Fourier wave with an arbitrary east amplitude. -/
def northFourierWave (k : ℝ) (u : ℤ → ℂ) : Amplitudes :=
  fun s => phase (k*s.2)*u s.1

/-- Section 2: magnetic translation increases the north momentum by the flux angle. -/
theorem prop1_translation_north_label (f : Flux) (k : ℝ) (u : ℤ → ℂ) :
    magneticTranslation f (northFourierWave k u) =
      northFourierWave (k+2*Real.pi*frequency f) (fun n => u (n+1)) := by
  funext s
  change omega f^s.2 * (phase (k*s.2)*u (s.1+1)) =
    phase ((k+2*Real.pi*frequency f)*s.2)*u (s.1+1)
  rw [add_mul, phase_add, phase_int_mul, phase_int_mul]
  unfold omega
  ring

theorem prop1_translation_commutes_east (f : Flux) :
    magneticTranslation f * east = east * magneticTranslation f := by
  ext v s
  rfl

/-- Magnetic translation also preserves an eigenlabel of the bare east shift. -/
theorem prop1_translation_preserves_east_label (f : Flux) (v : Amplitudes) (z : ℂ)
    (hv : east v = z • v) : east (magneticTranslation f v) = z • magneticTranslation f v := by
  change (east * magneticTranslation f) v = _
  rw [← prop1_translation_commutes_east]
  change magneticTranslation f (east v) = _
  rw [hv, map_smul]

theorem prop1_finite_length (f : Flux) :
    MeasurableSet (fullSpectrum f) ∧ spectralLength f ≠ ⊤ := by
  have hm : MeasurableSet (fullSpectrum f) := by
    rw [prop1_spectrum]
    exact (isClosed_le (P f).continuous.abs continuous_const).measurableSet
  have hb : fullSpectrum f ⊆ Icc (-4:ℝ) 4 := by
    rintro E ⟨k, hk⟩
    have hh := AubryAndre.realSpectrum_subset (frequency f) 1 (k/(2*Real.pi)) hk
    norm_num at hh
    constructor <;> linarith [hh.1, hh.2]
  exact ⟨hm, ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hb)⟩

theorem B_neg_conj (f : Flux) (ell : ℤ) (t : ℝ) : B f (-ell) t = conj (B f ell t) := by
  unfold B
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal]
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  apply intervalIntegral.integral_congr
  intro k hk
  simp only [phase, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    Int.cast_neg, neg_neg]
  congr 1
  push_cast
  ring

def directedLinkBranch (f : Flux) (e : ℝ) (branch : ℝ → ℝ) : Prop :=
  branch 0 = e ∧ AnalyticAt ℝ branch 0 ∧
    ∀ᶠ link in 𝓝 0, (linkedPath f link).charpoly.eval (branch link) = 0
theorem prop1_link_slope (f : Flux) (e : ℝ) (he : (P f).eval e = 0)
    (branch : ℝ → ℝ) (hb : directedLinkBranch f e branch) :
    |deriv branch 0| = rootWeight f e := by
  have hdiff := hb.2.1.differentiableAt
  have hd := HasDerivAt.comp (0:ℝ) ((P f).hasDerivAt (branch 0)) hdiff.hasDerivAt
  have hlevel : (fun link => (P f).eval (branch link)) =ᶠ[𝓝 0]
      (fun link => (f.q:ℝ)*link) := by
    filter_upwards [hb.2.2] with link hlink
    rw [prop1_directed_link] at hlink
    linarith
  have heq := (hd.congr_of_eventuallyEq hlevel.symm).unique
    ((hasDerivAt_id (0:ℝ)).const_mul (f.q:ℝ))
  simp only [mul_one, hb.1] at heq
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
  have hp : (P f).derivative.eval e ≠ 0 := by
    intro h
    rw [h, zero_mul] at heq
    exact hq heq.symm
  unfold rootWeight
  apply (eq_div_iff (abs_ne_zero.mpr hp)).mpr
  have habs := congrArg abs heq
  rw [abs_mul, show |(f.q:ℝ)| = (f.q:ℝ) from abs_of_nonneg (Nat.cast_nonneg f.q)] at habs
  simpa [mul_comm] using habs

theorem prop1_rolle_count (f : Flux) :
    ∃ e : Fin f.q ↪o ℝ, (∀ i, (P f).eval (e i) = 0) ∧
    ∃ c : Fin (f.q-1) ↪o ℝ,
      (∀ i, e ⟨i.val, by have := i.isLt; omega⟩ < c i ∧
        c i < e ⟨i.val+1, by have := i.isLt; omega⟩) ∧
      (∀ E, (P f).derivative.eval E = 0 ↔ E ∈ Set.range c) ∧
      (∀ i, (P f).derivative.derivative.eval (c i) ≠ 0) ∧
      (P f).derivative.natDegree = f.q-1 ∧ (P f).derivative.Splits := by
  exact rolle_count_of_roots f (prop1_polynomial f).2.1
    (path_centre_simple f)

def logDerivativeP (f : Flux) (E : ℝ) : ℝ := Real.log |(P f).derivative.eval E|
theorem prop1_log_concavity (f : Flux) (E : ℝ) (hE : (P f).derivative.eval E ≠ 0) :
    deriv (deriv (logDerivativeP f)) E ≤ 0 := by
  obtain ⟨e, he, c, hgap, hr, hcsimple, hdeg, hsplit⟩ := prop1_rolle_count f
  have hp : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [(prop1_polynomial f).2.1]
    exact Nat.ne_of_gt f.q_pos)
  have hex := roots_exhausted (P f).derivative hp (f.q-1) hdeg c
    (fun i => (hr _).mpr ⟨i, rfl⟩)
  exact log_polynomial_concavity (P f).derivative hp hsplit hex.2.2 E hE

theorem prop1_inverse_weight_convex (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : AnalyticAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    0 ≤ deriv (deriv (fun y => rootWeight f (e y))) x := by
  exact inverse_weight_convex_of_roots f (prop1_polynomial f).2.1
    (path_centre_simple f) e x he hl

theorem density_analytic (f : Flux) (x : ℝ) (hx : x ∈ band) :
    AnalyticAt ℝ (g f) x := by
  exact density_analytic_of_roots f (prop1_polynomial f).2.1 (prop1_simple_roots f) x hx
theorem weighted_error_bounded (f : Flux) :
    BddAbove {a : ℝ | ∃ x ∈ band, a = |Real.sqrt (1-x^2)*error f x|} := by
  unfold error
  refine ⟨4, ?_⟩
  rintro a ⟨x, hx, rfl⟩
  -- §3, Step 2: Proposition 2.3 at b=0 bounds the edge-weighted density by 2;
  -- the defining angular integral bounds the weighted reference by 1.
  have hg := MainSteps.weighted_density_bound f x hx
  have hm := MainSteps.weighted_reference_bound x (abs_lt.mpr hx)
  rw [mul_sub]
  exact (abs_sub _ _).trans (by linarith)

theorem density_interval_mass (f : Flux) (a b : ℝ)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (densityMeasure (g f) (Icc a b)).toReal = ∫ x in a..b, g f x := by
  have hc : ContinuousOn (g f) band := fun x hx => (density_analytic f x hx).continuousAt.continuousWithinAt
  have hsub : Ioo a b ⊆ band := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hm : AEStronglyMeasurable (g f) (volume.restrict (Icc a b)) := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo a b =ᵐ[volume] Icc a b)]
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_Ioo
  unfold densityMeasure
  rw [withDensity_apply _ measurableSet_Icc]
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (density_nonnegative f)) hm]
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem symmetric_sublevel_density (f : Flux) (t : ℝ) (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    (f.q:ℝ)*sublevelLength f t = 4*(∫ x in (-t/4)..t/4, g f x) := by
  have hm := congrArg (fun μ : Measure ℝ => μ (Icc (-t/4) (t/4))) (prop1_coarea f)
  have hmeas : Measurable (fun E : ℝ => (P f).eval E/4) := ((P f).continuous.div_const 4).measurable
  rw [energyMeasure, Measure.smul_apply, Measure.map_apply hmeas measurableSet_Icc] at hm
  have hpre : (fun E : ℝ => (P f).eval E/4) ⁻¹' Icc (-t/4) (t/4) =
      {E : ℝ | |(P f).eval E| ≤ t} := by
    ext E
    simp only [mem_preimage, mem_Icc, mem_ofPred_eq, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at hm
  have h := congrArg ENNReal.toReal hm
  have hq : 0 ≤ (f.q:ℝ)/4 := by positivity
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at h
  rw [density_interval_mass f (-t/4) (t/4) (by linarith) (by linarith) (by linarith)] at h
  change ((f.q:ℝ)/4)*sublevelLength f t = _ at h
  nlinarith

theorem bandwidth_density (f : Flux) :
    bandwidth f = 4*(∫ x in (-1:ℝ)..1, g f x) := by
  have h := symmetric_sublevel_density f 4 (by norm_num) le_rfl
  have hset : {E : ℝ | |(P f).eval E| ≤ 4} = fullSpectrum f := (prop1_spectrum f).symm
  unfold sublevelLength at h
  rw [hset] at h
  simpa [bandwidth, spectralLength] using h
theorem sublevel_density (f : Flux) (t₀ : ℝ) (h₀ : 0 ≤ t₀) (h₄ : t₀ ≤ 4) :
    (f.q:ℝ)*sublevelLength f t₀ = 4*(∫ x in (-t₀/4)..t₀/4, g f x) := by
  exact symmetric_sublevel_density f t₀ h₀ h₄

/-- Equation (3.2): the tick characteristic identity at tied whole-period wraps. -/
theorem prop3_tied_chambers (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) (z : ℂ) (hz : z≠0) :
    (tiedTick f k t).charpoly.eval z =
      (z/r (rapidity k))^f.q*(D f (rapidity k) z-(t:ℂ)) := by
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  have ha : -1≤t/4 ∧ t/4≤1 := by constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
  have hwrap : (f.q:ℝ)*(Real.arccos (t/4)/(f.q:ℝ))=Real.arccos (t/4) := by field_simp
  rw [tiedTick, prop6a_chambers f _ _ k hk z hz, hwrap]
  have hpair := phase_pair (Real.arccos (t/4))
  rw [Real.cos_arccos ha.1 ha.2] at hpair
  congr 1
  push_cast at hpair
  linear_combination -2*hpair

/-- §3.2, (3.3)–(3.4): implicit level differentiation identifies
the derivative of a simple eigenphase with phaseSlope. -/
theorem prop3_phase_derivative (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) (θ : ℝ → ℝ) (ha : AnalyticAt ℝ θ t)
    (hr : ∀ᶠ s in 𝓝 t, (tiedTick f k s).charpoly.eval (phase (θ s)) = 0) :
    deriv θ t = phaseSlope f k (phase (θ t)) := by
  have hn : ∀ᶠ s : ℝ in 𝓝 t, |s|<4 :=
    (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht
  have hl : (fun s => D f (rapidity k) (phase (θ s))) =ᶠ[𝓝 t] (fun s => (s:ℂ)) := by
    filter_upwards [hn, hr] with s hs hroot
    have hz : phase (θ s) ∈ tickRoots f k s := by
      simpa [tickRoots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] using hroot
    exact ((prop6a_simple f k s hk hs).2 _ hz).2.1
  exact StopProofs.inverse_phase_derivative f (rapidity k) θ t ha.differentiableAt hl
/-- §3.2: zero total phase derivative from the constant determinant one. -/
theorem prop3_zero_complex_phase (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) : ∑ z ∈ tickRoots f k t, (1/Dtheta f (rapidity k) z)=0 := by
  -- §3.2: share the determinant-one local eigenvalue-product proof.
  exact prop7_zero_complex_phase f k t hk ht

theorem prop3_zero_total_phase (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) : ∑ z ∈ tickRoots f k t, phaseSlope f k z = 0 := by
  have h := congrArg Complex.re (prop3_zero_complex_phase f k t hk ht)
  simpa [phaseSlope] using h
theorem prop3_positive_time (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) : R f k t =
    ∑ z ∈ (tickRoots f k t).filter (fun z => 0 < elapsedSlope f k z),
      elapsedSlope f k z := by
  classical
  have hs : ∑ z ∈ tickRoots f k t, elapsedSlope f k z = 0 := by
    simp only [elapsedSlope, ← Finset.mul_sum, prop3_zero_total_phase f k t hk ht, mul_zero]
  have hp : 2*(∑ z ∈ (tickRoots f k t).filter (fun z => 0<elapsedSlope f k z),
      elapsedSlope f k z) = ∑ z ∈ tickRoots f k t, |elapsedSlope f k z| := by
    have hh : 2*(∑ z ∈ (tickRoots f k t).filter (fun z => 0<elapsedSlope f k z),
        elapsedSlope f k z) =
        (∑ z ∈ tickRoots f k t, |elapsedSlope f k z|) +
        ∑ z ∈ tickRoots f k t, elapsedSlope f k z := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : 0<elapsedSlope f k z
      · simp [h, abs_of_pos h]; ring
      · simp [h, abs_of_nonpos (le_of_not_gt h)]
    simpa [hs] using hh
  have habs : (∑ z ∈ tickRoots f k t, |elapsedSlope f k z|) =
      (4*f.q:ℝ)/|Real.sin k| * ∑ z ∈ tickRoots f k t, |phaseSlope f k z| := by
    simp only [elapsedSlope, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ)≤4*f.q), Finset.mul_sum]
  rw [habs] at hp
  rw [R, if_neg hk, runningR]
  have he : (4*f.q:ℝ)/|Real.sin k| * (∑ z ∈ tickRoots f k t, |phaseSlope f k z|)=
      2*((2*f.q:ℝ)/|Real.sin k| * (∑ z ∈ tickRoots f k t, |phaseSlope f k z|)) := by ring
  rw [he] at hp
  linarith

theorem prop7_hamilton_equations (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) (θ : ℝ → ℝ) (ha : AnalyticAt ℝ θ k)
    (hr : ∀ᶠ s in 𝓝 k, (tiedTick f s t).charpoly.eval (phase (θ s)) = 0) :
    deriv (fun s => Real.log |rapidity s|) k / elapsedSlope f k (phase (θ k)) =
      (Dtheta f (rapidity k) (phase (θ k))/(4*f.q)).re ∧
    deriv θ k / elapsedSlope f k (phase (θ k)) =
      (-Drho f (rapidity k) (phase (θ k))/(4*f.q)).re := by
  let u : ℂ := rapidity k
  let z : ℂ := phase (θ k)
  have huR : rapidity k≠0 := by exact_mod_cast (running_controls k hk).1
  have hu : u≠0 := (running_controls k hk).1
  have hz : z≠0 := Complex.exp_ne_zero _
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  have hroot : z ∈ tickRoots f k t := by
    simpa [tickRoots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, z] using hr.self_of_nhds
  have hsimple := ((prop6a_simple f k t hk ht).2 z hroot).2.2
  have hreal : (Dtheta f u z).im=0 := StopProofs.Dtheta_real f u (θ k)
    (fun a => prop6a_trace_real f (rapidity k) (phase a) (StopProofs.phase_norm a))
  have hc : (Dtheta f u z).re≠0 := by
    intro h
    apply hsimple
    apply Complex.ext <;> simp [h, hreal, u]
  have hgrad : Dtheta f u z=((Dtheta f u z).re:ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have hslope : elapsedSlope f k z=-(4*f.q:ℝ)/Real.sin k * (1/(Dtheta f u z).re) := by
    unfold elapsedSlope phaseSlope
    change -(4*f.q:ℝ)/Real.sin k * (1/Dtheta f u z).re=_
    rw [hgrad]
    simp only [one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hrho := StopProofs.rho_derivative k hk huR
  have hs : ∀ᶠ s : ℝ in 𝓝 k, Real.sin s≠0 := Real.continuous_sin.continuousAt.eventually_ne hk
  have hlevel : (fun s => D f (rapidity s) (phase (θ s))) =ᶠ[𝓝 k] (fun _ => (t:ℂ)) := by
    filter_upwards [hs,hr] with s hs hroot
    have hz : phase (θ s) ∈ tickRoots f s t := by
      simpa [tickRoots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] using hroot
    exact ((prop6a_simple f s t hs ht).2 _ hz).2.1
  have hd := StopProofs.bivariate_chain_rule (fun p : ℂ × ℂ => D f p.1 p.2)
    (fun s => (rapidity s:ℂ)) (fun s => phase (θ s)) _ _ k
    (StopProofs.D_joint_differentiable f u z hu hz)
    (StopProofs.rapidity_derivative k hk).ofReal_comp
    (StopProofs.phase_derivative θ k ha.differentiableAt)
  have he := (hd.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const k (t:ℂ))
  have hrelation : (Real.sin k:ℂ)*Dtheta f u z*((deriv θ k:ℝ):ℂ)=Drho f u z := by
    dsimp [Dtheta, Drho, u, z] at *
    simp only [Complex.ofReal_neg, Complex.ofReal_div] at he
    have hkC : (Real.sin k:ℂ)≠0 := by exact_mod_cast hk
    field_simp [hkC] at he
    linear_combination he
  have hre := congrArg Complex.re hrelation
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, hreal, zero_mul] at hre
  have hden : (4*f.q:ℂ)=((4*(f.q:ℝ):ℝ):ℂ) := by push_cast; rfl
  constructor
  · change deriv (fun s => Real.log |rapidity s|) k / elapsedSlope f k z =
      (Dtheta f u z/(4*f.q)).re
    rw [hrho.deriv, hslope, hden, Complex.div_ofReal_re]
    field_simp [hk, hc, hq]
    <;> ring
  · change deriv θ k / elapsedSlope f k z = (-Drho f u z/(4*f.q)).re
    rw [hslope, hden, Complex.div_ofReal_re, Complex.neg_re]
    field_simp [hk, hc, hq]
    linear_combination -hre

def realBoundaryK (x : ℝ) : ℝ := (2/Real.pi)*∫ ψ in (0:ℝ)..Real.pi/2,
  if |x*Real.sin ψ| < 1 then (delta x ψ)⁻¹ else 0
def complexK (z : ℂ) : ℂ := ∫ ψ in (0:ℝ)..Real.pi/2,
  (Complex.sqrt (1-z^2*(Real.sin ψ : ℂ)^2))⁻¹
theorem elliptic_upper_boundary (x : ℝ) (hx : |x| ≠ 1) :
    Tendsto (fun y : ℝ => (2/Real.pi)*(complexK ((x:ℂ)+Complex.I*y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (wholeProfile x)) := by
  have h := (elliptic_complex_real_limit x hx).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hh := tendsto_const_nhds.mul (f := fun _ : ℝ => (2/Real.pi)) h
  simpa only [complexK, ellipticDiscriminant, elliptic_real_profile x hx] using hh
theorem boundary_value_profile (x : ℝ) (hx : |x| ≠ 1) :
    realBoundaryK x = wholeProfile x := by
  simpa only [realBoundaryK, elliptic_clipping_redundant, K] using elliptic_real_profile x hx

def siteDelta : Amplitudes := fun s => if s = (0,0) then 1 else 0
def siteMoment (f : Flux) (d : ℕ) : ℂ :=
  ((Polynomial.aeval (squareHarper f) (P f))^d) siteDelta (0,0)
/-- The whole-period return generating function Σ (t/16)^d siteMoment d,
equal to M(t/4) for |t| < 4. Despite its name, this is the Neumann
generating function. The Cauchy resolvents in Appendix A are squareSiteGreen
and harperSiteGreen. -/
def siteGreen (f : Flux) (t : ℝ) : ℂ := ∑' d : ℕ, (t/16 : ℂ)^d*siteMoment f d
/-- Corollary A.1(i), spectral pushforward; (2.3) and B.3,
the whole-period site moments. -/
theorem ordinary_site_moments (f : Flux) :
    Measure.map (fun E => (P f).eval E) (harperSiteLaw f) = squareSiteLaw ∧
    ∀ d : ℕ, siteMoment f d = (returnCount d : ℂ) := by
  -- A.1 Step 1: apply the origin spectral theorem to Φ∘P, then
  -- identify P(H) on the origin's qℤ² sublattice with the free square.
  -- §2 (2.3): Fourier orthogonality counts its closed lattice returns.
  exact ⟨ProveSiteRes.spectral_pushforward f,ProveSiteRes.whole_period_returns f⟩

/-- Corollary A.1 and (A.1): upper boundary values and
ordinary-energy readout, with the essential exclusion of t=0. -/
theorem ordinary_site_resolvent (f : Flux) (t : ℝ) (ht : 0 < |t| ∧ |t| < 4) :
    Tendsto (fun y : ℝ => squareSiteGreen ((t:ℂ)+Complex.I*y)) (𝓝[>] (0:ℝ))
      (𝓝 (((realSign t*M (t/4)/4:ℝ):ℂ) -
        Complex.I*(K (Real.sqrt (1-(t/4)^2))/(2*Real.pi):ℝ))) ∧
    ∀ E : ℝ, (P f).eval E = t →
      Tendsto (fun y : ℝ => 4*rootWeight f E*
        |(harperSiteGreen f ((E:ℂ)+Complex.I*y)).re|)
        (𝓝[>] (0:ℝ)) (𝓝 (M (t/4))) := by
  -- Appendix A.1 Step 2: the uniform torus covering, one-angle residue,
  -- dominated boundary limit, and the two elliptic arc substitutions.
  -- Step 3: Chambers' logarithmic derivative and the polynomial argument
  -- comparison give the same real boundary from either side of the slit.
  exact ⟨ProveSiteRes.free_green_boundary t ht.1 ht.2,
    fun E hE => ProveSiteRes.harper_ordinary_readout f E t hE ht.1 ht.2⟩

/-- Equation (2.3) and Corollary B.3: coefficientwise Neumann series. -/
theorem ordinary_site_neumann (f : Flux) (t : ℝ) (ht : |t| < 4) :
    HasSum (fun d : ℕ => (t/16 : ℂ)^d*siteMoment f d) (B f 0 t) := by
  -- §2 (2.3), Corollary B.3: coefficientwise comparison with the
  -- whole-period return series, after the phase-torus calculation of B.3.
  convert (phase_torus_resolvent f t ht).1 using 1
  ext d
  rw [show siteMoment f d = (returnCount d:ℂ) from ProveSiteRes.whole_period_returns f d,
    (phase_torus_moments f d).1]
  exact mul_comm _ _
theorem phase_torus_site_identity (f : Flux) (t : ℝ) (ht : |t| < 4) :
    B f 0 t = siteGreen f t := (ordinary_site_neumann f t ht).tsum_eq.symm

/-- Equation (2.3), Corollary B.3: the literal bounded-operator
Neumann readout, in addition to its all-amplitudes coefficient model. -/
theorem ordinary_site_operator_resolvent (f : Flux) (t : ℝ) (ht : |t| < 4) :
    B f 0 t = inner ℂ Preprint.originVector
      ((Ring.inverse ((1 : Preprint.SquareOperator)-(t/16:ℂ) •
        Polynomial.aeval (Preprint.hilbertH f) (P f))) Preprint.originVector) ∧
    ∀ d : ℕ, siteMoment f d = inner ℂ Preprint.originVector
      (((Polynomial.aeval (Preprint.hilbertH f) (P f))^d) Preprint.originVector) := by
  -- §2 (2.3), Corollary B.3: the coordinate realization preserves the
  -- whole-period moments. Apply the origin coefficient to the convergent
  -- bounded-operator Neumann series and compare its sum with B₀.
  have hm : ∀ d : ℕ, siteMoment f d = inner ℂ Preprint.originVector
      (((Polynomial.aeval (Preprint.hilbertH f) (P f))^d) Preprint.originVector) := by
    intro d
    rw [ProveSiteRes.origin_coefficient]
    have h := congrFun (ProveSiteRes.whole_period_coordinates f d Preprint.originVector) (0,0)
    rw [ProveSiteRes.origin_coordinates] at h
    exact h.symm
  refine ⟨?_, hm⟩
  apply (ordinary_site_neumann f t ht).unique
  convert ProveSiteRes.operator_neumann f t ht using 1
  ext d
  rw [hm d]

end HarperSquare
