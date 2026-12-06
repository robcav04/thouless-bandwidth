import HarperSquare.ProveWalk.ShiftedNodeLevels

/-! Proposition 6.5, Step 1: every actual image
derivative is tangent to the free-square level, by the node-level
pullback and the source Hamiltonian equation. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma shifted_node_derivative_tangent {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1)) :
    squareDifferential (A i (shiftedSource S j h k),B i (shiftedSource S j h k))
      (deriv (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s))) k) = 0 := by
  let γ := shiftedSource S j h
  let p := γ k
  let v := S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f p
  have hn := analytic_node_curve_derivative (A i) (B i) γ k v
    (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 (S.shifted_velocity ht j h k hw hh)
  have hpull := node_level_differential f p hpacket.1 (A i) (B i)
    (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 (hpacket.2.2 i).2.2.1 (hpacket.2.2 i).2.2.2.1
    (node_wrap_level_eventual f p hpacket.1 η hpacket.2.1 A B hpacket.2.2 i)
  have he := congrArg (fun L : TimePair →ₗ[ℂ] ℂ => L v) hpull
  change squareDifferential (A i p,B i p) (nodeDifferential (A i) (B i) p v) = levelDifferential f p v at he
  have hz : levelDifferential f p v = 0 := by
    dsimp only [v]
    rw [map_smul,levelDifferential_flow_tangent f p hpacket.1,smul_zero]
  rw [hz] at he
  rw [hn.deriv]
  exact he

end HarperSquare.ProveWalk
