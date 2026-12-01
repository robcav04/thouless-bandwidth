import HarperSquare.ProveCircuit.SquareDefinitions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.OpenQuotient

set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Topology
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

abbrev ChartPoints (x : ℝ) := Bool × Patch x
abbrev Overlap (x : ℝ) := {p : ChartPoints x | p.2.val.1 ≠ 0}
abbrev quotientMap (x : ℝ) : ChartPoints x → Curve x :=
  Quotient.mk (Relation.EqvGen.setoid (Transition x))
lemma quotient_continuous (x : ℝ) : Continuous (quotientMap x) :=
  continuous_quotient_mk' (s := Relation.EqvGen.setoid (Transition x))
lemma quotient_isQuotient (x : ℝ) : IsQuotientMap (quotientMap x) :=
  isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid (Transition x))

/-- Lemma 6.4(ii): v=1/u and S=R/u² preserve the palindromic quartic. -/
lemma reciprocal_property (x : ℝ) (p : Patch x) (hu : p.val.1 ≠ 0) :
    (p.val.2/p.val.1^2)^2 = quartic x (p.val.1⁻¹) := by
  have hp : p.val.2^2 = quartic x p.val.1 := p.property
  dsimp [quartic] at hp ⊢
  field_simp
  linear_combination hp

abbrev reciprocal (x : ℝ) (p : Overlap x) : Overlap x :=
  ⟨(!p.val.1, ⟨(p.val.2.val.1⁻¹,p.val.2.val.2/p.val.2.val.1^2),
    reciprocal_property x p.val.2 p.property⟩), inv_ne_zero p.property⟩

lemma reciprocal_involutive (x : ℝ) : Function.Involutive (reciprocal x) := by
  intro p
  apply Subtype.ext
  apply Prod.ext
  · simp [reciprocal]
  · apply Subtype.ext
    apply Prod.ext
    · simp [reciprocal]
    · change (p.val.2.val.2/p.val.2.val.1^2)/(p.val.2.val.1⁻¹)^2 = p.val.2.val.2
      rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 p.property)]

lemma reciprocal_continuous (x : ℝ) : Continuous (reciprocal x) := by
  have hu : Continuous (fun p : Overlap x => p.val.2.val.1) := by fun_prop
  have hR : Continuous (fun p : Overlap x => p.val.2.val.2) := by fun_prop
  have hs : Continuous (fun p : Overlap x => !p.val.1) :=
    (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
      (continuous_fst.comp continuous_subtype_val)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_subtype_rng.mpr
  apply hs.continuousAt.prodMk
  apply tendsto_subtype_rng.mpr
  exact (hu.continuousAt.inv₀ p.property).prodMk
    (hR.continuousAt.div (hu.continuousAt.pow 2) (pow_ne_zero 2 p.property))

def reciprocalHomeomorph (x : ℝ) : Overlap x ≃ₜ Overlap x where
  toFun := reciprocal x
  invFun := reciprocal x
  left_inv := reciprocal_involutive x
  right_inv := reciprocal_involutive x
  continuous_toFun := reciprocal_continuous x
  continuous_invFun := reciprocal_continuous x

lemma transition_symm (x : ℝ) (a b : ChartPoints x) (h : Transition x a b) :
    Transition x b a := by
  rcases h with ⟨hs,hu,hbu,hbR⟩
  refine ⟨hs.symm, ?_, ?_, ?_⟩
  · rw [hbu]; exact inv_ne_zero hu
  · rw [hbu, inv_inv]
  · rw [hbR, hbu]
    field_simp [hu]

lemma transition_trans (x : ℝ) (a b c : ChartPoints x)
    (h : Transition x a b) (k : Transition x b c) : a = c := by
  rcases h with ⟨hs,hu,hbu,hbR⟩
  rcases k with ⟨ht,hv,hcu,hcR⟩
  apply Prod.ext
  · cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;> simp_all
  · apply Subtype.ext
    apply Prod.ext
    · rw [hcu,hbu,inv_inv]
    · rw [hcR,hbR,hbu]
      field_simp [hu]

lemma curve_eq_iff (x : ℝ) (a b : ChartPoints x) :
    (Quotient.mk _ a : Curve x) = Quotient.mk _ b ↔ a = b ∨ Transition x a b := by
  constructor
  · intro h
    have he : Relation.EqvGen (Transition x) a b := Quotient.exact h
    clear h
    induction he with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b h ih =>
      rcases ih with he | ht
      · exact Or.inl he.symm
      · exact Or.inr (transition_symm x a b ht)
    | trans a b c h k ih1 ih2 =>
      rcases ih1 with rfl | ht
      · exact ih2
      rcases ih2 with rfl | hk
      · exact Or.inr ht
      · exact Or.inl (transition_trans x a b c ht hk)
  · rintro (rfl | h)
    · rfl
    · exact Quotient.sound (Relation.EqvGen.rel _ _ h)

lemma transition_reciprocal (x : ℝ) (a b : ChartPoints x) :
    Transition x a b ↔ ∃ h : a.2.val.1 ≠ 0, (reciprocal x ⟨a,h⟩).val = b := by
  constructor
  · rintro ⟨hs,hu,hbu,hbR⟩
    refine ⟨hu, Prod.ext ?_ (Subtype.ext (Prod.ext hbu.symm hbR.symm))⟩
    cases ha : a.1 <;> cases hb : b.1 <;> simp_all
  · rintro ⟨hu,rfl⟩
    refine ⟨?_,hu,rfl,rfl⟩
    change a.1 ≠ !a.1
    cases a.1 <;> decide

lemma overlap_open (x : ℝ) : IsOpen {a : ChartPoints x | a.2.val.1 ≠ 0} := by
  apply isOpen_ne.preimage
  fun_prop

/-- The gluing projection is open: the saturation of O is O together
with its reciprocal image on the open overlap. -/
lemma curve_quotient_open (x : ℝ) :
    IsOpenMap (quotientMap x) := by
  intro O hO
  apply ((quotient_isQuotient x).isCoinducing.isOpen_preimage).mp
  have he : (quotientMap x) ⁻¹'
      ((quotientMap x) '' O) =
      O ∪ Subtype.val '' (reciprocalHomeomorph x '' (Subtype.val ⁻¹' O : Set (Overlap x))) := by
    ext a
    constructor
    · rintro ⟨b,hb,heq⟩
      rcases (curve_eq_iff x b a).mp heq with rfl | ht
      · exact Or.inl hb
      · obtain ⟨hu,hr⟩ := (transition_reciprocal x b a).mp ht
        exact Or.inr ⟨reciprocal x ⟨b,hu⟩, ⟨⟨b,hu⟩,hb,rfl⟩,hr⟩
    · rintro (ha | ⟨b,⟨c,hc,hcb⟩,hba⟩)
      · exact ⟨a,ha,rfl⟩
      · refine ⟨c.val,hc,?_⟩
        apply (curve_eq_iff x c.val a).mpr
        right
        apply (transition_reciprocal x c.val a).mpr
        exact ⟨c.property, (congrArg Subtype.val hcb).trans hba⟩
  rw [he]
  apply hO.union
  apply (overlap_open x).isOpenMap_subtype_val
  exact (reciprocalHomeomorph x).isOpenMap _ (hO.preimage continuous_subtype_val)

lemma patch_openEmbedding (x : ℝ) (side : Bool) : IsOpenEmbedding (patchMap x side) := by
  have hc : Continuous (patchMap x side) :=
    (quotient_continuous x).comp (continuous_const.prodMk continuous_id)
  have hi : Function.Injective (patchMap x side) := by
    intro a b h
    rcases (curve_eq_iff x (side,a) (side,b)).mp h with he | ht
    · exact congrArg Prod.snd he
    · exact False.elim (ht.1 rfl)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
  apply (curve_quotient_open x).comp
  intro O hO
  have he : (fun a : Patch x => (side,a)) '' O = {side} ×ˢ O := by
    ext a
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨rfl,hp⟩
    · rintro ⟨hs,hp⟩; exact ⟨a.2,hp,Prod.ext hs.symm rfl⟩
  rw [he]
  exact (isOpen_discrete {side}).prod hO

end HarperSquare.ProveCircuit



