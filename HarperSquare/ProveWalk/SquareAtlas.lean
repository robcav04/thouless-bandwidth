import HarperSquare.PreprintSquareCurve
import Mathlib.Logic.Relation

/-! Lemma 6.4(ii): the explicit quartic atlas is glued
by (u,R) -> (1/u,R/u^2). The transition is an involution, so
equal quotient points in the two patches have exactly this relation.
This identifies the actual coordinate change for local-flow agreement. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma squareTransition_symm (x : ℝ) (a b : Bool × Preprint.SquarePatch x)
    (h : Preprint.SquareTransition x a b) : Preprint.SquareTransition x b a := by
  refine ⟨Ne.symm h.1,?_,?_,?_⟩
  · rw [h.2.2.1]
    exact inv_ne_zero h.2.1
  · rw [h.2.2.1,inv_inv]
  · rw [h.2.2.2,h.2.2.1]
    field_simp [h.2.1]

lemma squareTransition_two_steps (x : ℝ) (a b c : Bool × Preprint.SquarePatch x)
    (h : Preprint.SquareTransition x a b) (k : Preprint.SquareTransition x b c) : a = c := by
  have hs : a.1 = c.1 :=
    (show ∀ s t u : Bool, s ≠ t → t ≠ u → s = u from by decide) _ _ _ h.1 k.1
  apply Prod.ext hs
  apply Subtype.ext
  apply Prod.ext
  · rw [k.2.2.1,h.2.2.1,inv_inv]
  · rw [k.2.2.2,h.2.2.2,h.2.2.1]
    field_simp [h.2.1]

lemma square_atlas_eqvGen (x : ℝ) (a b : Bool × Preprint.SquarePatch x)
    (h : Relation.EqvGen (Preprint.SquareTransition x) a b) :
    a = b ∨ Preprint.SquareTransition x a b := by
  induction h with
  | rel a b hab => exact Or.inr hab
  | refl a => exact Or.inl rfl
  | symm a b hab ih =>
    rcases ih with he | ht
    · exact Or.inl he.symm
    · exact Or.inr (squareTransition_symm x a b ht)
  | trans a b c hab hbc ihab ihbc =>
    rcases ihab with he | ht
    · subst b
      exact ihbc
    · rcases ihbc with he | hu
      · subst c
        exact Or.inr ht
      · exact Or.inl (squareTransition_two_steps x a b c ht hu)

lemma square_patch_maps_eq (x : ℝ) (a b : Bool × Preprint.SquarePatch x)
    (h : Preprint.squarePatchMap x a.1 a.2 = Preprint.squarePatchMap x b.1 b.2) :
    a = b ∨ Preprint.SquareTransition x a b := by
  exact square_atlas_eqvGen x a b (Quotient.exact h)

end HarperSquare.ProveWalk
