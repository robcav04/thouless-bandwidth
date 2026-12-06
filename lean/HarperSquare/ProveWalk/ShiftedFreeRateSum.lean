import HarperSquare.ProveWalk.FreeLevelTime
import HarperSquare.ProveWalk.DisplacedImageRates
import HarperSquare.ProveWalk.ShiftedNodeLevels

/-! Proposition 6.5, Steps 1--2: the intrinsic one-site
elapsed-time rates on all actual displaced image paths sum to 2q
times the source speed. The sum retains root multiplicities and
both square-root choices. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma shifted_free_rate_sum {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) :
    (∑ i, (freeTimeRate x hx
        (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s))) k+
      freeTimeRate x hx
        (fun s : ℝ => (-A i (shiftedSource S j h s),-B i (shiftedSource S j h s))) k)) =
      2*(f.q:ℂ)*S.speed j ((k:ℂ)+h*Complex.I) := by
  let p := shiftedSource S j h k
  have hp := fun i : Fin (2*f.q-1) =>
    (shifted_node_level_eventually S ht j h k hw hh η A B hpacket i).self_of_nhds
  have hneg := node_image_packet_neg f p η A B hpacket
  have hm := fun i : Fin (2*f.q-1) =>
    (shifted_node_level_eventually S ht j h k hw hh η
      (fun i p => -A i p) (fun i p => -B i p) hneg i).self_of_nhds
  have hdual : ∀ i,
      freeLevelTime x hx (A i p,B i p) (Preprint.flowVelocity freeFlux (A i p,B i p)) = 1 ∧
      freeLevelTime x hx (-A i p,-B i p) (Preprint.flowVelocity freeFlux (-A i p,-B i p)) = 1 := by
    intro i
    exact ⟨free_level_time_dual x hx _ (hp i).2 (hp i).1,
      free_level_time_dual x hx _ (hm i).2 (hm i).1⟩
  exact displaced_image_time_rates S ht j h k hw hh η A B hpacket
    (fun i => freeLevelTime x hx (A i p,B i p))
    (fun i => freeLevelTime x hx (-A i p,-B i p)) hdual

end HarperSquare.ProveWalk
