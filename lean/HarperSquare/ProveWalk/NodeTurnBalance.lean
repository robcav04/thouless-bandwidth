import HarperSquare.ProveWalk.NodeBoundarySums

/-! Proposition 6.5, Step 3: cancellation on the original
momentum subdivision, including the empty-subdivision case. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Set
namespace HarperSquare.ProveWalk

lemma node_turn_boundary_balance (f : Flux) (n : ℕ) (F : TimePair → ℂ)
    (t : Fin (n+1) → ℝ) (hmono : Monotone t) (γ : Fin f.q → ℝ → TimePair)
    (η a b : Fin n → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : ∀ i j s, s ∈ Icc (t i.castSucc) (t i.succ) →
      NodeImagePacket f (γ j s) (η i j) (a i j) (b i j))
    (σ : Equiv.Perm (Fin f.q)) (hend : ∀ j, γ j (t (Fin.last n)) = γ (σ j) (t 0)) :
    (∑ i, ∑ j, nodeImageSum f F (γ j (t i.castSucc)) (a i j) (b i j)) =
      ∑ i, ∑ j, nodeImageSum f F (γ j (t i.succ)) (a i j) (b i j) := by
  cases n with
  | zero => simp
  | succ n =>
    refine node_packet_boundary_balance f n F
      (fun i j => γ j (t i.castSucc)) (fun i j => γ j (t i.succ)) η a b ?_ ?_ ?_ σ ?_
    · intro i j
      exact hpacket i j _ ⟨le_rfl,hmono (by change i.val ≤ i.val+1; omega)⟩
    · intro i j
      exact hpacket i j _ ⟨hmono (by change i.val ≤ i.val+1; omega),le_rfl⟩
    · intro i j
      simp only [Fin.castSucc_succ]
    · intro j
      exact hend j

end HarperSquare.ProveWalk


