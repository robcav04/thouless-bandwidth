import HarperSquare.Clock
import Mathlib.Analysis.Fourier.AddCircle

/-! §3.2 after (3.3). The scalar layer operator is multiplication
by R in the Fourier representation. Its layer coordinates are Fourier
coefficients, and the Fourier modes are the individual layer states. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped Topology
open MeasureTheory
namespace HarperSquare.WalkSteps

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

abbrev ScalarLayerSpace := C(AddCircle (2*Real.pi), ℂ)

def scanSymbol (f : Flux) (t : ℝ) (ht : |t|<4) : ScalarLayerSpace := by
  let hp : Function.Periodic (fun k => (R f k t:ℂ)) (2*Real.pi) :=
    fun k => congrArg Complex.ofReal ((prop7_density_symmetries f t ht).1 k)
  have hr : Continuous (fun k : ℝ => R f k t) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    have hA : ContinuousAt (fun p : ℝ × ℝ => R f p.1 p.2) (k,t) :=
      (prop7_density_analytic f k t ht).continuousAt
    have hB : ContinuousAt (fun u : ℝ => (u,t)) k :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun u : ℝ => (u,t))
      (g := fun p : ℝ × ℝ => R f p.1 p.2) hA hB
  exact ⟨hp.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hr)⟩

def scanLayerOperator (f : Flux) (t : ℝ) (ht : |t|<4) :
    Module.End ℂ ScalarLayerSpace where
  toFun F := scanSymbol f t ht * F
  map_add' F G := mul_add _ F G
  map_smul' c F := by ext k; simp [mul_left_comm]

def scalarLayerShift (j : ℤ) : Module.End ℂ ScalarLayerSpace where
  toFun F := fourier j * F
  map_add' F G := mul_add _ F G
  map_smul' c F := by ext k; simp [mul_left_comm]

lemma scan_operator_translation (f : Flux) (t : ℝ) (ht : |t|<4) (j : ℤ) :
    scanLayerOperator f t ht * scalarLayerShift j =
      scalarLayerShift j * scanLayerOperator f t ht := by
  ext F k
  change scanSymbol f t ht k * (fourier j k * F k) =
    fourier j k * (scanSymbol f t ht k * F k)
  ring

lemma fourier_phase (j : ℤ) (k : ℝ) :
    fourier j (k : AddCircle (2*Real.pi)) = phase ((j:ℝ)*k) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  field_simp
  <;> ring

/-- The (i,j) matrix element depends only on the net layer displacement i-j. -/
lemma scan_operator_matrix_element (f : Flux) (t : ℝ) (ht : |t|<4) (i j : ℤ) :
    fourierCoeff (scanLayerOperator f t ht (fourier j)) i = B f (i-j) t := by
  rw [fourierCoeff_eq_intervalIntegral _ i 0]
  simp only [zero_add, scanLayerOperator, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.mul_apply, scanSymbol, ContinuousMap.coe_mk,
    Function.Periodic.lift_coe, fourier_phase, smul_eq_mul,
    one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.real_smul, B]
  congr 1
  apply intervalIntegral.integral_congr
  intro k hk
  dsimp only
  have hp : phase (-((i-j:ℤ):ℝ)*k) = phase ((-i:ℤ)*k)*phase ((j:ℝ)*k) := by
    rw [← StopProofs.phase_add]
    congr 1
    push_cast
    ring
  rw [hp]
  ring

end HarperSquare.WalkSteps
