import HarperSquare.ProveWalk.SquareAtlas

/-! Lemma 6.4(ii): the explicit quartic has two distinct
points over u=0. A local time chart may therefore be shrunk to
exclude a different point when forming its local flow. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma squareCurve_nontrivial (x : ℝ) : Nontrivial (Preprint.SquareCurve x) := by
  let a : Preprint.SquarePatch x := ⟨(0,1),by norm_num [Preprint.SquarePatch,Preprint.squareQuartic]⟩
  let b : Preprint.SquarePatch x := ⟨(0,-1),by norm_num [Preprint.SquarePatch,Preprint.squareQuartic]⟩
  refine ⟨⟨Preprint.squarePatchMap x true a,Preprint.squarePatchMap x true b,?_⟩⟩
  intro he
  rcases square_patch_maps_eq x (true,a) (true,b) he with h | h
  · have hs := congrArg (fun p : Bool × Preprint.SquarePatch x => p.2.val.2) h
    norm_num [a,b] at hs
  · exact h.1 rfl

end HarperSquare.ProveWalk
