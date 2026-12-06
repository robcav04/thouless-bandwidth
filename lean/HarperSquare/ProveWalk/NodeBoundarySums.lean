import HarperSquare.ProveWalk.SignedImages

/-! Proposition 6.5, Steps 2--3: the complete image lists
at a chart boundary match with multiplicity and with both signs.
All internal endpoints therefore cancel, and the source monodromy
also cancels the two ends of the momentum turn. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
namespace HarperSquare.ProveWalk

def nodeImageSum (f : Flux) (F : TimePair → ℂ) (p : TimePair)
    (a b : Fin (2*f.q-1) → TimePair → ℂ) : ℂ :=
  ∑ t : Fin (2*f.q-1) × Bool, F (signedImage (a t.1 p,b t.1 p) t.2)

lemma node_image_sum_eq (f : Flux) (F : TimePair → ℂ) (p : TimePair)
    (η a b θ c d : Fin (2*f.q-1) → TimePair → ℂ)
    (hA : NodeImagePacket f p η a b) (hB : NodeImagePacket f p θ c d) :
    nodeImageSum f F p a b = nodeImageSum f F p c d := by
  obtain ⟨π,hπ⟩ := match_node_image_lists f p η a b θ c d hA hB
  unfold nodeImageSum
  calc
    _ = ∑ t, F (signedImage (c (π t).1 p,d (π t).1 p) (π t).2) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hπ t]
    _ = _ := Equiv.sum_comp π (fun t => F (signedImage (c t.1 p,d t.1 p) t.2))

lemma balanced_piece_sums (n : ℕ) (A B : Fin (n+1) → ℂ)
    (hjoin : ∀ i : Fin n, B i.castSucc = A i.succ)
    (hend : B (Fin.last n) = A 0) : (∑ i, A i) = ∑ i, B i := by
  rw [Fin.sum_univ_succ A,Fin.sum_univ_castSucc B,hend]
  simp_rw [hjoin]
  ring

lemma node_packet_boundary_balance (f : Flux) (n : ℕ) (F : TimePair → ℂ)
    (start finish : Fin (n+1) → Fin f.q → TimePair)
    (η a b : Fin (n+1) → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ)
    (hstart : ∀ i j, NodeImagePacket f (start i j) (η i j) (a i j) (b i j))
    (hfinish : ∀ i j, NodeImagePacket f (finish i j) (η i j) (a i j) (b i j))
    (hjoin : ∀ (i : Fin n) j, finish i.castSucc j = start i.succ j)
    (σ : Equiv.Perm (Fin f.q)) (hend : ∀ j, finish (Fin.last n) j = start 0 (σ j)) :
    (∑ i, ∑ j, nodeImageSum f F (start i j) (a i j) (b i j)) =
      ∑ i, ∑ j, nodeImageSum f F (finish i j) (a i j) (b i j) := by
  apply balanced_piece_sums n
  · intro i
    apply Finset.sum_congr rfl
    intro j _
    have he := hjoin i j
    have hp := hfinish i.castSucc j
    rw [he] at hp ⊢
    exact node_image_sum_eq f F _ _ _ _ _ _ _ hp (hstart i.succ j)
  · calc
      _ = ∑ j, nodeImageSum f F (start 0 (σ j)) (a 0 (σ j)) (b 0 (σ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have he := hend j
        have hp := hfinish (Fin.last n) j
        rw [he] at hp ⊢
        exact node_image_sum_eq f F _ _ _ _ _ _ _ hp (hstart 0 (σ j))
      _ = _ := Equiv.sum_comp σ (fun j => nodeImageSum f F (start 0 j) (a 0 j) (b 0 j))

end HarperSquare.ProveWalk
