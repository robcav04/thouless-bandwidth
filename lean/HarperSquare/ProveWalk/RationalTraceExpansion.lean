import HarperSquare.ProveWalk.RationalPrimitiveConstant
import HarperSquare.ProveWalk.FieldAxialTrace

/-! Corollary B.3, final paragraph: identify the literal
rational period trace with its image in the embedded rational field
and its iterated Laurent expansion. This preserves the package CT
convention coefficient by coefficient. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped LaurentSeries RatFunc
namespace HarperSquare.ProveWalk

def coefficientLaurentHom {F G : Type*} [Field F] [Field G] (φ : F →+* G) :
    LaurentSeries F →+* LaurentSeries G where
  toFun := fun a => a.map φ
  map_zero' := by ext n; simp
  map_one' := by ext n; simp
  map_add' := by intro a b; ext n; simp
  map_mul' := by
    intro a b
    exact HahnSeries.map_mul φ.toNonUnitalRingHom

def ratfuncLaurentHom (F : Type*) [Field F] : RatFunc F →+* LaurentSeries F := algebraMap _ _

def iteratedExpansionHom : RatFunc (RatFunc ℂ) →+* IteratedLaurent :=
  (coefficientLaurentHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))).comp
    (ratfuncLaurentHom (RatFunc ℂ))

lemma iteratedExpansionHom_apply (a : RatFunc (RatFunc ℂ)) :
    iteratedExpansionHom a = iteratedExpansion a := rfl

lemma ratfunc_laurent_constant {F : Type*} [Field F] (a : F) :
    ratfuncLaurentHom F (algebraMap F (RatFunc F) a) = HahnSeries.C a := by
  simpa only [ratfuncLaurentHom,Polynomial.coe_C,PowerSeries.coe_C,RatFunc.coePolynomial_eq_algebraMap,
    RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C] using
      (RatFunc.coe_coe (Polynomial.C a)).symm

lemma iteratedExpansionHom_constant (c : ℂ) :
    iteratedExpansionHom (algebraMap ℂ (RatFunc (RatFunc ℂ)) c) = formalConstant c := by
  rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (RatFunc (RatFunc ℂ))]
  change (ratfuncLaurentHom (RatFunc ℂ)
    (algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ)) (algebraMap ℂ (RatFunc ℂ) c))).map
      (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)) = _
  rw [ratfunc_laurent_constant (F := RatFunc ℂ),HahnSeries.map_C]
  change HahnSeries.C (ratfuncLaurentHom ℂ (algebraMap ℂ (RatFunc ℂ) c)) = _
  rw [ratfunc_laurent_constant]
  rfl

lemma iteratedExpansionHom_u :
    iteratedExpansionHom (algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ)) RatFunc.X) = formalUCoordinate := by
  change (ratfuncLaurentHom (RatFunc ℂ)
    (algebraMap (RatFunc ℂ) (RatFunc (RatFunc ℂ)) RatFunc.X)).map
      (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)) = _
  rw [ratfunc_laurent_constant (F := RatFunc ℂ),HahnSeries.map_C,RatFunc.coe_X]
  rfl

lemma iteratedExpansionHom_z : iteratedExpansionHom RatFunc.X = formalZCoordinate := by
  change (ratfuncLaurentHom (RatFunc ℂ) RatFunc.X).map
    (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)) = _
  rw [show ratfuncLaurentHom (RatFunc ℂ) RatFunc.X =
    HahnSeries.single (1:ℤ) (1:RatFunc ℂ) from RatFunc.coe_X]
  unfold formalZCoordinate
  apply HahnSeries.ext
  funext n
  simp only [HahnSeries.map_coeff,HahnSeries.coeff_single]
  split_ifs <;> simp

lemma ordered_trace_map {F G : Type*} [Field F] [Field G] (φ : F →+* G)
    (A : ℕ → Mat₂ F) (n : ℕ) :
    φ (ordered A n).trace = (ordered (fun j => (A j).map φ) n).trace := by
  have hm := ringMatrix₂Product_map φ A n
  rw [ringMatrix₂Product_eq_ordered,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [Matrix.trace_fin_two,Matrix.map_apply,map_add] using ht

lemma rowOver_map {F G : Type*} [Field F] [Field G] (φ : F →+* G) (ω u z Y : F) (j : ℕ) :
    (rowOver ω u z Y j).map φ = rowOver (φ ω) (φ u) (φ z) (φ Y) j := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rowOver]

lemma iteratedExpansion_Dsymbol (f : Flux) :
    iteratedExpansion (Dsymbol f) =
      (ordered (fun j => rowOver (formalConstant (omega f)) formalUCoordinate formalZCoordinate (-1) j) f.q).trace := by
  rw [← iteratedExpansionHom_apply]
  unfold Dsymbol
  let A : ℕ → Mat₂ (RatFunc (RatFunc ℂ)) := fun j =>
    rowOver (algebraMap ℂ _ (omega f)) (algebraMap (RatFunc ℂ) _ RatFunc.X) RatFunc.X (-1) j
  have hm := ordered_trace_map (F := RatFunc (RatFunc ℂ)) (G := IteratedLaurent)
    iteratedExpansionHom A f.q
  have he : iteratedExpansionHom (ordered A f.q).trace =
      (ordered (fun j => (A j).map iteratedExpansionHom) f.q).trace := by
    simpa only [] using! hm
  change iteratedExpansionHom (ordered A f.q).trace = _
  rw [he]
  apply congrArg (fun A : ℕ → Mat₂ IteratedLaurent => (ordered A f.q).trace)
  funext j
  dsimp only [A]
  have hr := rowOver_map (F := RatFunc (RatFunc ℂ)) (G := IteratedLaurent) iteratedExpansionHom
    (algebraMap ℂ _ (omega f)) (algebraMap (RatFunc ℂ) _ RatFunc.X) RatFunc.X (-1) j
  simpa only [iteratedExpansionHom_constant,iteratedExpansionHom_u,iteratedExpansionHom_z,map_neg,map_one] using! hr

lemma rational_fieldD_expansion (f : Flux) :
    rationalLaurentField.subtype (fieldD f rationalUCoordinate rationalZCoordinate) =
      (ordered (fun j => rowOver (formalConstant (omega f)) formalUCoordinate formalZCoordinate (-1) j) f.q).trace := by
  change rationalLaurentField.subtype (fieldD f rationalUCoordinate rationalZCoordinate) = _
  unfold fieldD
  rw [ordered_trace_map]
  apply congrArg (fun A : ℕ → Mat₂ IteratedLaurent => (ordered A f.q).trace)
  funext j
  rw [rowOver_map]
  rfl

lemma phase_trace_constant_as_rational (f : Flux) (d : ℕ) :
    CT (CT (Dsymbol f^d)) = iteratedConstant
      (rationalLaurentField.subtype ((fieldD f rationalUCoordinate rationalZCoordinate)^d)) := by
  rw [← iteratedExpansion_constant,← iteratedExpansionHom_apply,map_pow,
    iteratedExpansionHom_apply,iteratedExpansion_Dsymbol,← rational_fieldD_expansion]
  rfl

end HarperSquare.ProveWalk
