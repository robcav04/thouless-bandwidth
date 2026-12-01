import HarperSquare.ProveCircuit.CircuitCluster

/-! The two stopped clusters inside an ordered cyclic phase window. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

/-- Rotating the ordered stopped spectrum to the first complete cluster gives
q copies of Θ followed by q copies of Θ+π, as in Proposition 7.1. -/
lemma stopped_window_clusters (q : ℕ) (hq : 0 < q) (y : Fin (2*q) → ℝ)
    (hm : Monotone y) (hw : ∀ i j, y i-y j ≤ 2*Real.pi)
    (hp : ∀ i j, phase (y i)^2 = phase (y j)^2)
    (hc : (Finset.univ.filter (fun i => phase (y i) = phase (y ⟨0,by omega⟩))).card = q) :
    haveI : NeZero (2*q) := ⟨by omega⟩
    ∃ a : Fin (2*q), ∃ Θ : ℝ,
      0 < a.val ∧ a.val ≤ q ∧
      (∀ i, phaseWindow y a i = if i.val < q then Θ else Θ+Real.pi) ∧
      phase Θ ^ 2 = phase (y ⟨0,by omega⟩)^2 := by
  classical
  haveI : NeZero (2*q) := ⟨by omega⟩
  let z : Fin (2*q) := ⟨0,by omega⟩
  let L := Finset.univ.filter (fun i => y i = y z)
  let B := Finset.univ.filter (fun i => y i-y z = Real.pi)
  let U := Finset.univ.filter (fun i => y i < y z+2*Real.pi)
  have hlevel (i : Fin (2*q)) : y i-y z = 0 ∨ y i-y z = Real.pi ∨ y i-y z = 2*Real.pi :=
    opposite_phase_window _ _ (sub_nonneg.mpr (hm (by change (0:ℕ) ≤ i.val; omega))) (hw i z) (hp i z)
  have hphaseπ : phase (y z+Real.pi) ≠ phase (y z) := by
    rw [StopProofs.phase_add]
    have hh : phase Real.pi = -1 := by simp [phase,Complex.exp_pi_mul_I]
    rw [hh,mul_neg_one]
    intro he
    have hz : phase (y z) ≠ 0 := Complex.exp_ne_zero _
    exact hz (by linear_combination -(1/2:ℂ)*he)
  have hBeq : B = (Finset.univ.filter (fun i => phase (y i) = phase (y z)))ᶜ := by
    ext i
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl]
    rcases hlevel i with h | h | h
    · have he : y i = y z := by linarith
      simp [he,Real.pi_pos.ne]
    · have he : y i = y z+Real.pi := by linarith
      simp [h,he,hphaseπ]
    · have he : y i = y z+2*Real.pi := by linarith
      have hp' : phase (y i) = phase (y z) := (phase_eq_iff _ _).mpr ⟨1,by simp; linarith⟩
      simp [h,hp',Real.pi_pos.ne']
  have hBc : B.card = q := by
    rw [hBeq,Finset.card_compl]
    simp only [Fintype.card_fin]
    rw [hc]
    omega
  have hLc : L.card ≤ q := by
    have hsub : L ⊆ Finset.univ.filter (fun i => phase (y i)=phase (y z)) := by
      intro i hi
      have he : y i = y z := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg phase he⟩
    exact (Finset.card_le_card hsub).trans hc.le
  have hLpos : 0 < L.card := by
    apply Finset.card_pos.mpr
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hLU : U = L ∪ B := by
    ext i
    simp only [U,L,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    rcases hlevel i with h | h | h <;> constructor <;> intro hh
    · exact Or.inl (by linarith)
    · linarith [Real.pi_pos]
    · exact Or.inr h
    · linarith [Real.pi_pos]
    · exfalso; linarith
    · rcases hh with hh | hh <;> linarith [Real.pi_pos]
  have hdis : Disjoint L B := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hb).2
    linarith [Real.pi_pos]
  have hUc : U.card = L.card+q := by rw [hLU,Finset.card_union_of_disjoint hdis,hBc]
  have hLprefix (i : Fin (2*q)) : y i = y z ↔ i.val < L.card := by
    exact finite_rank_prefix (fun i => y i=y z)
      (fun i j hij hj => le_antisymm ((hm hij).trans_eq hj)
        (hm (by change (0:ℕ) ≤ i.val; omega))) i
  have hUprefix (i : Fin (2*q)) : y i < y z+2*Real.pi ↔ i.val < L.card+q := by
    simpa only [← hUc] using finite_rank_prefix (fun i => y i < y z+2*Real.pi)
      (fun i j hij hj => lt_of_le_of_lt (hm hij) hj) i
  have htemplate (i : Fin (2*q)) :
      y i = if i.val < L.card then y z else if i.val < L.card+q then y z+Real.pi else y z+2*Real.pi := by
    split_ifs with h1 h2
    · exact (hLprefix i).mpr h1
    · have hn : y i ≠ y z := fun he => h1 ((hLprefix i).mp he)
      have hu := (hUprefix i).mpr h2
      rcases hlevel i with h | h | h
      · exact (hn (by linarith)).elim
      · linarith
      · exfalso; linarith
    · have hn : ¬y i < y z+2*Real.pi := fun he => h2 ((hUprefix i).mp he)
      linarith [hw i z]
  let a : Fin (2*q) := ⟨L.card,by omega⟩
  refine ⟨a,y z+Real.pi,hLpos,hLc,?_,?_⟩
  · intro i
    have hv := rankRotation_val a i
    have ht := htemplate (rankRotation a i)
    unfold phaseWindow
    by_cases hi : i.val < q
    · have hn : i.val+a.val < 2*q := by dsimp [a]; omega
      rw [if_pos hn,if_pos hi,add_zero]
      rw [if_pos hn] at hv
      rw [hv] at ht
      have h1 : ¬i.val+a.val < L.card := by dsimp [a]; omega
      have h2 : i.val+a.val < L.card+q := by dsimp [a]; omega
      simpa only [if_neg h1,if_pos h2] using ht
    · rw [if_neg hi]
      by_cases hn : i.val+a.val < 2*q
      · rw [if_pos hn,add_zero]
        rw [if_pos hn] at hv
        rw [hv] at ht
        have h1 : ¬i.val+a.val < L.card := by dsimp [a]; omega
        have h2 : ¬i.val+a.val < L.card+q := by dsimp [a]; omega
        rw [if_neg h1,if_neg h2] at ht
        linarith
      · rw [if_neg hn]
        rw [if_neg hn] at hv
        rw [hv] at ht
        have h1 : i.val+a.val-2*q < L.card := by dsimp [a]; have := i.isLt; omega
        rw [if_pos h1] at ht
        linarith
  · rw [StopProofs.phase_add]
    have hh : phase Real.pi = -1 := by simp [phase,Complex.exp_pi_mul_I]
    rw [hh,mul_neg_one,neg_sq]

end HarperSquare.ProveCircuit
