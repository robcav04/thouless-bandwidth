import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.ContinuousMap.Units

/-! Proposition 2.1, Bloch reassembly: a continuous family of finite
Hilbert-space operators acts faithfully by multiplication on L² of the
Bloch torus. The faithfulness uses the full support of Haar measure. -/
noncomputable section
open scoped ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Filter
namespace HarperSquare.ProveSite

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure X) [IsFiniteMeasure μ]

def multiplicationL2 : C(X,H →L[ℂ] H) →L[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
  ((ContinuousLinearMap.id ℂ (H →L[ℂ] H)).holderL μ ∞ 2 2).comp
    (ContinuousMap.toLp ∞ μ ℂ)

theorem multiplicationL2_ae (f : C(X,H →L[ℂ] H)) (v : Lp H 2 μ) :
    multiplicationL2 μ f v =ᵐ[μ] fun x => f x (v x) := by
  have hh := (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).coeFn_holder (r := 2) (p := ∞) (q := 2)
    (ContinuousMap.toLp (E := H →L[ℂ] H) ∞ μ ℂ f) v
  filter_upwards [hh,ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ∞) μ f] with x hx hf
  simpa only [multiplicationL2,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.holderL_apply_apply,ContinuousLinearMap.id_apply,hf] using hx

theorem multiplicationL2_one : multiplicationL2 (H := H) μ 1=1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [multiplicationL2_ae μ 1 v] with x hx
  simpa using hx

theorem multiplicationL2_mul (f g : C(X,H →L[ℂ] H)) :
    multiplicationL2 μ (f*g)=multiplicationL2 μ f*multiplicationL2 μ g := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [multiplicationL2_ae μ (f*g) v,
    multiplicationL2_ae μ f (multiplicationL2 μ g v),multiplicationL2_ae μ g v]
    with x hfg hf hg
  change multiplicationL2 μ (f*g) v x=multiplicationL2 μ f (multiplicationL2 μ g v) x
  rw [hfg,hf,hg]
  rfl

theorem multiplicationL2_star (f : C(X,H →L[ℂ] H)) :
    multiplicationL2 μ (star f)=(multiplicationL2 μ f).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (∫ x, inner ℂ (w x) (multiplicationL2 μ (star f) v x) ∂μ)=
    ∫ x, inner ℂ (multiplicationL2 μ f w x) (v x) ∂μ
  apply integral_congr_ae
  filter_upwards [multiplicationL2_ae μ (star f) v,multiplicationL2_ae μ f w] with x hv hw
  rw [hv,hw]
  exact ContinuousLinearMap.adjoint_inner_right (f x) (w x) (v x)

def multiplicationRep : C(X,H →L[ℂ] H) →⋆ₐ[ℂ] (Lp H 2 μ →L[ℂ] Lp H 2 μ) where
  toFun := multiplicationL2 μ
  map_one' := multiplicationL2_one μ
  map_mul' := multiplicationL2_mul μ
  map_zero' := map_zero (multiplicationL2 μ)
  map_add' := map_add (multiplicationL2 μ)
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,multiplicationL2_one]
  map_star' := multiplicationL2_star μ

theorem multiplicationL2_toLp (f : C(X,H →L[ℂ] H)) (v : C(X,H)) :
    multiplicationL2 μ f (ContinuousMap.toLp 2 μ ℂ v)=
      ContinuousMap.toLp 2 μ ℂ
        (⟨fun x => f x (v x),by fun_prop⟩ : C(X,H)) := by
  apply Lp.ext
  filter_upwards [multiplicationL2_ae μ f (ContinuousMap.toLp 2 μ ℂ v),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ v,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ
      (⟨fun x => f x (v x),by fun_prop⟩ : C(X,H))] with x hf hv hfv
  rw [hf,hv,hfv]
  rfl

theorem multiplicationRep_injective [μ.IsOpenPosMeasure] :
    Function.Injective (multiplicationRep (H := H) μ) := by
  intro f g h
  ext x v
  have hh := congrArg (fun A : Lp H 2 μ →L[ℂ] Lp H 2 μ =>
    A (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.const X v))) h
  change multiplicationL2 μ f (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.const X v))=
    multiplicationL2 μ g (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.const X v)) at hh
  rw [multiplicationL2_toLp,multiplicationL2_toLp] at hh
  have hc := ContinuousMap.toLp_injective (𝕜 := ℂ) μ hh
  exact congrArg (fun z : C(X,H) => z x) hc

end HarperSquare.ProveSite


