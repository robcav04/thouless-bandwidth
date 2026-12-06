import HarperSquare.ProveCircuit.CircuitJets
import HarperSquare.ProveCircuit.CircuitEndpoint

/-! Smooth continuation reverses the ranks within each stopped cluster,
Proposition 7.1, second paragraph. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

def reverseClusterRank (q : ℕ) (m : Fin (2*q)) : Fin (2*q) :=
  if h : m.val < q then ⟨q-1-m.val,by have := m.isLt; omega⟩
  else ⟨3*q-1-m.val,by have := m.isLt; omega⟩

lemma reverseClusterRank_val (q : ℕ) (m : Fin (2*q)) :
    (reverseClusterRank q m).val = if m.val < q then q-1-m.val else 3*q-1-m.val := by
  unfold reverseClusterRank
  split_ifs <;> rfl

lemma reverseClusterRank_involutive (q : ℕ) : Function.Involutive (reverseClusterRank q) := by
  intro m
  apply Fin.ext
  simp only [reverseClusterRank_val]
  split_ifs <;> have := m.isLt <;> omega

def clusterReversal (q : ℕ) : Equiv.Perm (Fin (2*q)) where
  toFun := reverseClusterRank q
  invFun := reverseClusterRank q
  left_inv := reverseClusterRank_involutive q
  right_inv := reverseClusterRank_involutive q

lemma clusterReversal_twice (q : ℕ) (m : Fin (2*q)) :
    clusterReversal q (clusterReversal q m) = m := reverseClusterRank_involutive q m

lemma clusterReversal_half (q : ℕ) (m : Fin (2*q)) :
    (clusterReversal q m).val < q ↔ m.val < q := by
  change (reverseClusterRank q m).val < q ↔ _
  unfold reverseClusterRank
  split_ifs <;> dsimp <;> have := m.isLt <;> omega

lemma clusterReversal_anti (q : ℕ) (i j : Fin (2*q)) (hij : i < j)
    (hh : i.val < q ↔ j.val < q) : clusterReversal q j < clusterReversal q i := by
  change (reverseClusterRank q j).val < (reverseClusterRank q i).val
  unfold reverseClusterRank
  split_ifs <;> dsimp <;> have := i.isLt <;> have := j.isLt <;> omega

/-- The ordered incoming phases have strictly decreasing first derivatives
within every stopped cluster. Distinctness rules out tangential coincidence. -/
lemma stopped_slopes_antitone (q : ℕ) (a b Θ : ℝ) (hab : a < b)
    (u : Fin (2*q) → ℝ → ℝ) (d : Fin (2*q) → ℝ)
    (hd : ∀ j, HasDerivAt (u j) (d j) b)
    (hz : ∀ j, u j b = if j.val < q then Θ else Θ+Real.pi)
    (hi : Function.Injective (fun j => (u j b,d j)))
    (hm : ∀ k ∈ Ioo a b, StrictMono (fun j => u j k)) :
    ∀ i j, i < j → (i.val < q ↔ j.val < q) → d j < d i := by
  intro i j hij hhalf
  have he : u i b = u j b := by
    rw [hz,hz]
    by_cases hh : i.val < q
    · rw [if_pos hh,if_pos (hhalf.mp hh)]
    · have hn : ¬j.val < q := fun h => hh (hhalf.mpr h)
      rw [if_neg hh,if_neg hn]
  have hne : d i ≠ d j := by
    intro hh
    exact (ne_of_lt hij) (hi (Prod.ext he hh))
  by_contra hn
  have hlt : d i < d j := lt_of_le_of_ne (le_of_not_gt hn) hne
  have hcross := (positive_derivative_crossing (u j) (u i) b (d j) (d i)
    (hd j) (hd i) he.symm hlt).1
  have ha : ∀ᶠ k in 𝓝[<] b, a < k :=
    (show ∀ᶠ k in 𝓝 b, a < k from Ioi_mem_nhds hab).filter_mono nhdsWithin_le_nhds
  obtain ⟨k,hk,hak,hkb⟩ := (hcross.and (ha.and self_mem_nhdsWithin)).exists
  exact (not_lt_of_gt ((hm k ⟨hak,hkb⟩) hij)) hk

/-- Following the analytic germs across a stop reverses the q ranks in each
cluster. The reversed lifts are ordered throughout the next open half-turn. -/
lemma reversed_phases_ordered (q : ℕ) (hq : 0 < q) (a b c Θ : ℝ) (hab : a < b) (hbc : b < c)
    (u : Fin (2*q) → ℝ → ℝ) (hu : ∀ j, Continuous (u j)) (d : Fin (2*q) → ℝ)
    (hd : ∀ j, HasDerivAt (u j) (d j) b)
    (hz : ∀ j, u j b = if j.val < q then Θ else Θ+Real.pi)
    (hi : Function.Injective (fun j => (u j b,d j)))
    (hm : ∀ k ∈ Ioo a b, StrictMono (fun j => u j k))
    (hs : ∀ k ∈ Ioo b c, Function.Injective (fun j => phase (u j k))) :
    ∀ k ∈ Ioo b c, StrictMono (fun j => u (clusterReversal q j) k) ∧
      ∀ i j, u (clusterReversal q i) k-u (clusterReversal q j) k < 2*Real.pi := by
  have hanti := stopped_slopes_antitone q a b Θ hab u d hd hz hi hm
  apply initial_phase_order q hq b c Θ hbc (fun j => u (clusterReversal q j))
    (fun j => hu _) (fun j => d (clusterReversal q j)) (fun j => hd _) ?_ ?_ ?_
  · intro j
    rw [hz]
    simp only [clusterReversal_half]
  · intro i j hij hh
    apply hanti _ _ (clusterReversal_anti q i j hij hh)
    simpa only [clusterReversal_half] using hh.symm
  · intro k hk i j hij
    apply (clusterReversal q).injective
    exact hs k hk hij

end HarperSquare.ProveCircuit
