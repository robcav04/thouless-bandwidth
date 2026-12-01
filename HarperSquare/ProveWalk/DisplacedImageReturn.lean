import HarperSquare.ProveWalk.DisplacedImageTransport
import HarperSquare.ProveWalk.NodeTurnBalance
import HarperSquare.ProveWalk.BasedLoops
import HarperSquare.ProveWalk.SquareFlowTransitivity

/-! Proposition 6.5, Step 3: endpoint cancellation with
multiplicity, followed by basing all image paths at one point.
Only their TOTAL real elapsed time is asserted to be a return. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma DisplacedNodeTurn.image_boundary_balance {f : Flux} {x : ℝ}
    (T : DisplacedNodeTurn f x) (connector : Preprint.SquareCurve x → ℂ) :
    (∑ r : Fin T.pieces × (Fin f.q × (Fin (2*f.q-1) × Bool)),
      connector (T.imagePath r.1 r.2 (T.subdivision r.1.castSucc))) =
    ∑ r : Fin T.pieces × (Fin f.q × (Fin (2*f.q-1) × Bool)),
      connector (T.imagePath r.1 r.2 (T.subdivision r.1.succ)) := by
  let F : TimePair → ℂ := fun p => connector (guardedSquareCurve x (squareQuarticCoordinates p))
  have hlast : T.subdivision (Fin.last T.pieces) = 2*Real.pi := T.last
  have hend : ∀ j, shiftedSource T.strip j T.height (T.subdivision (Fin.last T.pieces)) =
      shiftedSource T.strip (T.branches.monodromy j) T.height (T.subdivision 0) := by
    intro j
    rw [T.first,hlast]
    exact T.source_turn j
  have h := node_turn_boundary_balance f T.pieces F T.subdivision T.monotone
    (fun j => shiftedSource T.strip j T.height) T.node T.a T.b T.packet T.branches.monodromy hend
  simpa only [Fintype.sum_prod_type,DisplacedNodeTurn.imagePath,signed_node_path_value,nodeImageSum,F] using h

lemma DisplacedNodeTurn.image_return {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    [T2Space (Preprint.SquareCurve x)] [Nontrivial (Preprint.SquareCurve x)]
    (M : SquareFlowModel x) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (hmap : Continuous (Preprint.squarePatchMap x true)) (base : Preprint.SquareCurve x) :
    M.flow.act (2*(f.q:ℂ)*((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ)) base = base := by
  classical
  choose connector hconnect using (fun p : Preprint.SquareCurve x => M.transitive hx base p)
  let start := fun r : Fin T.pieces × (Fin f.q × (Fin (2*f.q-1) × Bool)) =>
    T.imagePath r.1 r.2 (T.subdivision r.1.castSucc)
  let finish := fun r : Fin T.pieces × (Fin f.q × (Fin (2*f.q-1) × Bool)) =>
    T.imagePath r.1 r.2 (T.subdivision r.1.succ)
  let times := fun r : Fin T.pieces × (Fin f.q × (Fin (2*f.q-1) × Bool)) =>
    ∫ s in T.subdivision r.1.castSucc..T.subdivision r.1.succ, T.imageRate hx r.1 r.2 s
  have hreturn := based_balanced_paths_return M.flow base start finish times connector
    (fun r => hconnect (start r)) (fun r => hconnect (finish r))
    (fun r => T.image_advance M ht hx hmap r.1 r.2) (T.image_boundary_balance connector)
  have hsum : (∑ r, times r) =
      2*(f.q:ℂ)*((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ) := by
    simpa only [times,Fintype.sum_prod_type] using T.image_total_time ht hx hmap
  rwa [hsum] at hreturn

end HarperSquare.ProveWalk
