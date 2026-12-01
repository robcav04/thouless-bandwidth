import HarperSquare.ProveCircuit.CircuitOrder
import Mathlib.Algebra.Group.Fin.Basic

/-! Rotating a finite cyclic window of lifted phases in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

def rankRotation {N : ℕ} [NeZero N] (a : Fin N) : Equiv.Perm (Fin N) := Equiv.addRight a

def phaseWindow {N : ℕ} [NeZero N] (t : Fin N → ℝ) (a m : Fin N) : ℝ :=
  t (rankRotation a m) + if m.val+a.val < N then 0 else 2*Real.pi

lemma rankRotation_val {N : ℕ} [NeZero N] (a m : Fin N) :
    (rankRotation a m).val = if m.val+a.val < N then m.val+a.val else m.val+a.val-N := by
  change (m+a).val = _
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

lemma window_wrap_count {N : ℕ} [NeZero N] (a : Fin N) :
    (Finset.univ.filter (fun m : Fin N => ¬m.val+a.val < N)).card = a.val := by
  classical
  by_cases ha : a.val = 0
  · simp [ha,Nat.not_lt.mpr (Nat.le_of_lt a.isLt)]
  · let b : Fin N := ⟨N-a.val,by omega⟩
    have he : Finset.univ.filter (fun m : Fin N => ¬m.val+a.val < N) = Finset.Ici b := by
      ext m
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ici,Fin.le_def]
      dsimp [b]
      omega
    rw [he,Fin.card_Ici]
    dsimp [b]
    omega

/-- Moving the cyclic window by a ranks adds 2πa to the sum of its lifts,
the displayed zero-sum calculation in Proposition 7.1. -/
lemma phaseWindow_sum {N : ℕ} [NeZero N] (t : Fin N → ℝ) (a : Fin N) :
    ∑ m, phaseWindow t a m = (∑ m, t m) + 2*Real.pi*a.val := by
  classical
  unfold phaseWindow
  rw [Finset.sum_add_distrib]
  have hr : (∑ m, t (rankRotation a m)) = ∑ m, t m := Equiv.sum_comp (rankRotation a) t
  rw [hr]
  congr 1
  have he : (∑ m : Fin N, if m.val+a.val < N then (0:ℝ) else 2*Real.pi) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N => ¬m.val+a.val < N), 2*Real.pi := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs <;> simp_all
  rw [he,Finset.sum_const,window_wrap_count]
  simp [mul_comm]

lemma phaseWindow_phase {N : ℕ} [NeZero N] (t : Fin N → ℝ) (a m : Fin N) :
    phase (phaseWindow t a m) = phase (t (rankRotation a m)) := by
  unfold phaseWindow
  split_ifs
  · simp
  · exact (phase_eq_iff _ _).mpr ⟨1,by simp⟩

lemma phaseWindow_order {N : ℕ} [NeZero N] (t : Fin N → ℝ)
    (hm : StrictMono t) (hw : ∀ i j, t i-t j < 2*Real.pi) (a : Fin N) :
    StrictMono (phaseWindow t a) ∧ ∀ i j, phaseWindow t a i - phaseWindow t a j < 2*Real.pi := by
  have hv := rankRotation_val a
  have hcmp (i j : Fin N) (hi : ¬i.val+a.val < N) (hj : j.val+a.val < N) :
      rankRotation a i < rankRotation a j := by
    change (rankRotation a i).val < (rankRotation a j).val
    rw [hv,hv,if_neg hi,if_pos hj]
    omega
  constructor
  · intro i j hij
    unfold phaseWindow
    by_cases hi : i.val+a.val < N <;> by_cases hj : j.val+a.val < N
    · simp only [if_pos hi,if_pos hj,add_zero]
      apply hm
      change (rankRotation a i).val < (rankRotation a j).val
      rw [hv,hv,if_pos hi,if_pos hj]
      exact Nat.add_lt_add_right hij a.val
    · simp only [if_pos hi,if_neg hj,add_zero]
      linarith [hw (rankRotation a i) (rankRotation a j)]
    · have : i.val < j.val := hij
      omega
    · simp only [if_neg hi,if_neg hj]
      have hlt : rankRotation a i < rankRotation a j := by
        change (rankRotation a i).val < (rankRotation a j).val
        rw [hv,hv,if_neg hi,if_neg hj]
        have : i.val < j.val := hij
        omega
      linarith [hm hlt]
  · intro i j
    unfold phaseWindow
    by_cases hi : i.val+a.val < N <;> by_cases hj : j.val+a.val < N
    · simpa only [if_pos hi,if_pos hj,add_zero] using hw (rankRotation a i) (rankRotation a j)
    · simp only [if_pos hi,if_neg hj,add_zero]
      linarith [hw (rankRotation a i) (rankRotation a j),Real.pi_pos]
    · simp only [if_neg hi,if_pos hj,add_zero]
      linarith [hm (hcmp i j hi hj)]
    · simpa only [if_neg hi,if_neg hj,add_sub_add_right_eq_sub] using hw (rankRotation a i) (rankRotation a j)

end HarperSquare.ProveCircuit
