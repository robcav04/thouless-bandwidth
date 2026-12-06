import HarperSquare.ProveWalk.ShiftedNodeAdvance
import HarperSquare.ProveWalk.ShiftedFreeRateSum
import HarperSquare.ProveWalk.SignedImages

/-! Proposition 6.5, Steps 2--3: retain both square-root
choices in the actual image paths, their intrinsic elapsed-time rates,
and their local-to-global time advances. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

def signedNodes {ι : Type*} (A : ι → TimePair → ℂ) (ε : Bool) : ι → TimePair → ℂ :=
  fun i p => if ε then -A i p else A i p

lemma signed_nodes_pair {ι : Type*} (A B : ι → TimePair → ℂ) (ε : Bool) (i : ι) (p : TimePair) :
    (signedNodes A ε i p,signedNodes B ε i p) = signedImage (A i p,B i p) ε := by
  cases ε <;> simp [signedNodes,signedImage]

lemma signed_node_packet (f : Flux) (p : TimePair)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ) (hp : NodeImagePacket f p η A B) (ε : Bool) :
    NodeImagePacket f p η (signedNodes A ε) (signedNodes B ε) := by
  cases ε
  · exact hp
  · exact node_image_packet_neg f p η A B hp

def signedNodeRate {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (hx : 0 < |x| ∧ |x| < 1) (S : BranchStrip C) (j : Fin f.q) (h : ℝ)
    (A B : Fin (2*f.q-1) → TimePair → ℂ) (r : Fin (2*f.q-1) × Bool) : ℝ → ℂ :=
  freeTimeRate x hx (fun k : ℝ =>
    (signedNodes A r.2 r.1 (shiftedSource S j h k),signedNodes B r.2 r.1 (shiftedSource S j h k)))

def signedNodePath {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (j : Fin f.q) (h : ℝ)
    (A B : Fin (2*f.q-1) → TimePair → ℂ) (r : Fin (2*f.q-1) × Bool) :
    ℝ → Preprint.SquareCurve x :=
  shiftedNodeCurve x S j h (signedNodes A r.2 r.1) (signedNodes B r.2 r.1)

lemma signed_node_path_value {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (j : Fin f.q) (h : ℝ)
    (A B : Fin (2*f.q-1) → TimePair → ℂ) (r : Fin (2*f.q-1) × Bool) (k : ℝ) :
    signedNodePath S j h A B r k = guardedSquareCurve x (squareQuarticCoordinates
      (signedImage (A r.1 (shiftedSource S j h k),B r.1 (shiftedSource S j h k)) r.2)) := by
  unfold signedNodePath shiftedNodeCurve
  rw [signed_nodes_pair]

lemma signed_node_rate_sum {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hp : NodeImagePacket f (shiftedSource S j h k) η A B) :
    (∑ r, signedNodeRate hx S j h A B r k) = 2*(f.q:ℂ)*S.speed j ((k:ℂ)+h*Complex.I) := by
  simpa only [signedNodeRate,signedNodes,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,if_false,if_true,add_comm] using shifted_free_rate_sum S ht hx j h k hw hh η A B hp

lemma signed_node_rate_continuousAt {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hp : NodeImagePacket f (shiftedSource S j h k) η A B) (r : Fin (2*f.q-1) × Bool)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    ContinuousAt (signedNodeRate hx S j h A B r) k :=
  shifted_free_rate_continuousAt S ht hx j h k hw hh η (signedNodes A r.2) (signedNodes B r.2)
    (signed_node_packet f _ η A B hp r.2) r.1 hmap

lemma signed_node_advance {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    [T2Space (Preprint.SquareCurve x)] [Nontrivial (Preprint.SquareCurve x)]
    (M : SquareFlowModel x) (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h : ℝ) (hh : h ≠ 0) (a b : ℝ) (hab : a ≤ b)
    (hw : ∀ k ∈ Icc a b, (k:ℂ)+h*Complex.I ∈ branchStripInterior S)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hp : ∀ k ∈ Icc a b, NodeImagePacket f (shiftedSource S j h k) η A B)
    (r : Fin (2*f.q-1) × Bool) (hmap : Continuous (Preprint.squarePatchMap x true)) :
    M.flow.act (∫ s in a..b, signedNodeRate hx S j h A B r s)
      (signedNodePath S j h A B r a) = signedNodePath S j h A B r b :=
  shifted_node_advance M S ht hx j h hh a b hab hw η (signedNodes A r.2) (signedNodes B r.2)
    (fun k hk => signed_node_packet f _ η A B (hp k hk) r.2) r.1 hmap

end HarperSquare.ProveWalk
