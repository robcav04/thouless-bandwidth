import HarperSquare.WalkSteps.ScanOperator
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! §3.2 after (3.3): the bounded operator on actual square-summable
layer amplitudes, obtained by the unitary Fourier representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory AddCircle
namespace HarperSquare.WalkSteps

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

abbrev MomentumL2 := Lp ℂ 2 (@haarAddCircle (2*Real.pi) inferInstance)
abbrev HilbertLayers := lp (fun _ : ℤ => ℂ) 2

def layerFourier : MomentumL2 ≃ₗᵢ[ℂ] HilbertLayers := fourierBasis.repr

def momentumMultiplier (m : ScalarLayerSpace) : MomentumL2 →L[ℂ] MomentumL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL haarAddCircle ∞ 2 2
    (ContinuousMap.toLp ∞ haarAddCircle ℂ m)

lemma momentumMultiplier_ae (m : ScalarLayerSpace) (F : MomentumL2) :
    momentumMultiplier m F =ᵐ[haarAddCircle] fun x => m x*F x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ haarAddCircle ℂ m) F
  filter_upwards [h,ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ∞) haarAddCircle m] with x hx hm
  simpa only [momentumMultiplier,ContinuousLinearMap.holderL_apply_apply,hm,
    ContinuousLinearMap.mul_apply'] using hx

lemma momentumMultiplier_toLp (m F : ScalarLayerSpace) :
    momentumMultiplier m (ContinuousMap.toLp 2 haarAddCircle ℂ F)=
      ContinuousMap.toLp 2 haarAddCircle ℂ (m*F) := by
  apply Lp.ext
  filter_upwards [momentumMultiplier_ae m (ContinuousMap.toLp 2 haarAddCircle ℂ F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle F,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) haarAddCircle (m*F)] with x h1 h2 h3
  simp only [h1,h2,h3,ContinuousMap.mul_apply]

lemma momentumMultiplier_commute (m n : ScalarLayerSpace) :
    (momentumMultiplier m).comp (momentumMultiplier n)=
      (momentumMultiplier n).comp (momentumMultiplier m) := by
  apply ContinuousLinearMap.ext
  intro F
  apply Lp.ext
  filter_upwards [momentumMultiplier_ae m (momentumMultiplier n F),momentumMultiplier_ae n F,
    momentumMultiplier_ae n (momentumMultiplier m F),momentumMultiplier_ae m F] with x h1 h2 h3 h4
  simpa only [ContinuousLinearMap.comp_apply,h1,h2,h3,h4,mul_left_comm] using
    (mul_left_comm (m x) (n x) (F x))

def layerMultiplier (m : ScalarLayerSpace) : HilbertLayers →L[ℂ] HilbertLayers :=
  layerFourier.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumMultiplier m).comp layerFourier.symm.toLinearIsometry.toContinuousLinearMap)

def layerBasisVector (j : ℤ) : HilbertLayers := layerFourier (fourierBasis j)

lemma layerBasisVector_delta (j : ℤ) : layerBasisVector j=lp.single 2 j (1:ℂ) :=
  fourierBasis.repr_self j

def scanHilbertOperator (f : Flux) (t : ℝ) (ht : |t|<4) : HilbertLayers →L[ℂ] HilbertLayers :=
  layerMultiplier (scanSymbol f t ht)

def hilbertLayerShift (j : ℤ) : HilbertLayers →L[ℂ] HilbertLayers := layerMultiplier (fourier j)

lemma hilbertLayerShift_basis (ℓ j : ℤ) :
    hilbertLayerShift ℓ (layerBasisVector j)=layerBasisVector (ℓ+j) := by
  simp only [hilbertLayerShift,layerMultiplier,layerBasisVector,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply,coe_fourierBasis]
  apply congrArg layerFourier
  change momentumMultiplier (fourier ℓ) (ContinuousMap.toLp 2 haarAddCircle ℂ (fourier j))=
    ContinuousMap.toLp 2 haarAddCircle ℂ (fourier (ℓ+j))
  rw [momentumMultiplier_toLp]
  apply congrArg (ContinuousMap.toLp 2 haarAddCircle ℂ)
  apply ContinuousMap.ext
  intro x
  exact fourier_add.symm

lemma layerMultiplier_commute (m n : ScalarLayerSpace) :
    (layerMultiplier m).comp (layerMultiplier n)=
      (layerMultiplier n).comp (layerMultiplier m) := by
  apply ContinuousLinearMap.ext
  intro F
  simp only [layerMultiplier,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]
  exact congrArg layerFourier (congrArg (fun M : MomentumL2 →L[ℂ] MomentumL2 =>
    M (layerFourier.symm F)) (momentumMultiplier_commute m n))

lemma layerMultiplier_matrix (m : ScalarLayerSpace) (i j : ℤ) :
    inner ℂ (layerBasisVector i) (layerMultiplier m (layerBasisVector j)) =
      fourierCoeff (m*fourier j : ScalarLayerSpace) i := by
  simp only [layerBasisVector,layerMultiplier,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]
  rw [layerFourier.inner_map_map]
  simp only [coe_fourierBasis]
  change inner ℂ (ContinuousMap.toLp 2 haarAddCircle ℂ (fourier i))
    (momentumMultiplier m (ContinuousMap.toLp 2 haarAddCircle ℂ (fourier j)))=_
  rw [momentumMultiplier_toLp,ContinuousMap.inner_toLp,fourierCoeff]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp [fourier_neg,smul_eq_mul,mul_comm])

lemma scanHilbert_matrix (f : Flux) (t : ℝ) (ht : |t|<4) (i j : ℤ) :
    inner ℂ (layerBasisVector i) (scanHilbertOperator f t ht (layerBasisVector j)) = B f (i-j) t := by
  rw [scanHilbertOperator,layerMultiplier_matrix]
  exact scan_operator_matrix_element f t ht i j

lemma scanHilbert_translation (f : Flux) (t : ℝ) (ht : |t|<4) (j : ℤ) :
    (scanHilbertOperator f t ht).comp (hilbertLayerShift j)=
      (hilbertLayerShift j).comp (scanHilbertOperator f t ht) :=
  layerMultiplier_commute (scanSymbol f t ht) (fourier j)

end HarperSquare.WalkSteps
