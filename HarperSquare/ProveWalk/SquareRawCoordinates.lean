import HarperSquare.ProveWalk.SquareChartComparison
import Mathlib.Analysis.Meromorphic.Order

/-! Lemma 6.4(ii), as used in Proposition 6.5 Step 3:
meromorphic affine coordinates on the concrete compact quartic.
The reciprocal patch formulas include the totalized values at infinity;
only punctured germs will be compared there. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma quarticTransition_involutive (p : TimePair) (hp : p.1 ≠ 0) :
    quarticTransition (quarticTransition p) = p := by
  apply Prod.ext
  · simp [quarticTransition]
  · dsimp [quarticTransition]
    field_simp [hp]

def normalizedSquarePatch (x : ℝ) (p : Bool × Preprint.SquarePatch x) : TimePair :=
  if p.1 then p.2.val else quarticTransition p.2.val

lemma normalized_square_transition (x : ℝ) (a b : Bool × Preprint.SquarePatch x)
    (h : Preprint.SquareTransition x a b) : normalizedSquarePatch x a = normalizedSquarePatch x b := by
  have he : b.2.val = quarticTransition a.2.val := Prod.ext h.2.2.1 h.2.2.2
  rcases a with ⟨s,a⟩
  rcases b with ⟨t,b⟩
  cases s <;> cases t
  · exact False.elim (h.1 rfl)
  · exact he.symm
  · change a.val = quarticTransition b.val
    rw [he,quarticTransition_involutive a.val h.2.1]
  · exact False.elim (h.1 rfl)

def squareRawCoordinates (x : ℝ) : Preprint.SquareCurve x → TimePair :=
  Quotient.lift (normalizedSquarePatch x) (fun a b h => by
    rcases square_atlas_eqvGen x a b h with he | ht
    · exact congrArg (normalizedSquarePatch x) he
    · exact normalized_square_transition x a b ht)

lemma square_raw_true (x : ℝ) (p : Preprint.SquarePatch x) :
    squareRawCoordinates x (Preprint.squarePatchMap x true p) = p.val := rfl

lemma square_raw_false (x : ℝ) (p : Preprint.SquarePatch x) :
    squareRawCoordinates x (Preprint.squarePatchMap x false p) = quarticTransition p.val := rfl

def squareRawZ (x : ℝ) (P : Preprint.SquareCurve x) : ℂ :=
  (2*(x:ℂ)*(squareRawCoordinates x P).1-Complex.I*(squareRawCoordinates x P).2)/
    (1+(squareRawCoordinates x P).1^2)

end HarperSquare.ProveWalk
