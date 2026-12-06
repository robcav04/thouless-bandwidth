import HarperSquare.ProveCircuit.CircuitReversal
import HarperSquare.ProveCircuit.Ranks

/-! Arithmetic of the two stopped reversals, Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open HarperSquare.Preprint
namespace HarperSquare.ProveCircuit

lemma rank_cast_injective (f : Flux) :
    Function.Injective (fun m : Fin (2*f.q) => (m.val : ZMod (2*f.q))) := by
  intro i j hij
  apply Fin.ext
  have hh := (ZMod.natCast_eq_natCast_iff i.val j.val (2*f.q)).mp hij
  change i.val%(2*f.q) = j.val%(2*f.q) at hh
  simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh

lemma rotation_rank_cast (f : Flux) (a m : Fin (2*f.q)) :
    ((rankRotation a m).val : ZMod (2*f.q)) = (m.val : ZMod (2*f.q))+a.val := by
  change ((m+a).val : ZMod (2*f.q)) = _
  rw [Fin.val_add,ZMod.natCast_mod,Nat.cast_add]

lemma inverse_rotation_rank_cast (f : Flux) (a m : Fin (2*f.q)) :
    (((rankRotation a).symm m).val : ZMod (2*f.q)) = (m.val : ZMod (2*f.q))-a.val := by
  have hh := rotation_rank_cast f a ((rankRotation a).symm m)
  rw [Equiv.apply_symm_apply] at hh
  linear_combination -hh

lemma reversal_rank_cast (f : Flux) (m : Fin (2*f.q)) :
    ((clusterReversal f.q m).val : ZMod (2*f.q)) = (f.q : ZMod (2*f.q))-1-m.val := by
  have hN : 2*(f.q : ZMod (2*f.q)) = 0 := by
    have hh := ZMod.natCast_self (2*f.q)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
  have hv : (clusterReversal f.q m).val+m.val+1 = if m.val < f.q then f.q else 3*f.q := by
    change (reverseClusterRank f.q m).val+m.val+1 = _
    unfold reverseClusterRank
    split_ifs <;> dsimp <;> have := m.isLt <;> omega
  by_cases hm : m.val < f.q
  · rw [if_pos hm] at hv
    have hc : ((clusterReversal f.q m).val : ZMod (2*f.q)) + (m.val : ZMod (2*f.q)) + 1 =
        (f.q : ZMod (2*f.q)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod (2*f.q))) hv
    linear_combination hc
  · rw [if_neg hm] at hv
    have hc : ((clusterReversal f.q m).val : ZMod (2*f.q)) + (m.val : ZMod (2*f.q)) + 1 =
        3*(f.q : ZMod (2*f.q)) := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ZMod (2*f.q))) hv
    linear_combination hc+hN

def clusterReflection (f : Flux) (a : Fin (2*f.q)) : Equiv.Perm (Fin (2*f.q)) :=
  ((rankRotation a).symm.trans (clusterReversal f.q)).trans (rankRotation a)

lemma reflection_rank_cast (f : Flux) (a m : Fin (2*f.q)) :
    ((clusterReflection f a m).val : ZMod (2*f.q)) =
      2*(a.val : ZMod (2*f.q))+f.q-1-m.val := by
  change ((rankRotation a (clusterReversal f.q ((rankRotation a).symm m))).val : ZMod (2*f.q)) = _
  rw [rotation_rank_cast,reversal_rank_cast,inverse_rotation_rank_cast]
  ring

lemma clusterReflection_twice (f : Flux) (a m : Fin (2*f.q)) :
    clusterReflection f a (clusterReflection f a m) = m := by
  apply rank_cast_injective f
  change ((clusterReflection f a (clusterReflection f a m)).val : ZMod (2*f.q)) = (m.val : ZMod (2*f.q))
  rw [reflection_rank_cast,reflection_rank_cast]
  ring

/-- The zero-sum congruence turns the composite reflection into +2p, exactly
as in the displayed composition in the proof of Proposition 7.1. -/
lemma two_cluster_reversals (f : Flux) (a m : Fin (2*f.q)) (ha : f.q ∣ a.val+f.p) :
    clusterReversal f.q (clusterReflection f a m) = rankMonodromy f m := by
  apply rank_cast_injective f
  change ((clusterReversal f.q (clusterReflection f a m)).val : ZMod (2*f.q)) =
    ((rankMonodromy f m).val : ZMod (2*f.q))
  rw [reversal_rank_cast,reflection_rank_cast]
  have hN : 2*(f.q : ZMod (2*f.q)) = 0 := by
    have hh := ZMod.natCast_self (2*f.q)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
  obtain ⟨n,hn⟩ := ha
  have hcast : (a.val : ZMod (2*f.q)) + (f.p : ZMod (2*f.q)) =
      (f.q : ZMod (2*f.q))*(n : ZMod (2*f.q)) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun k : ℕ => (k : ZMod (2*f.q))) hn
  have hc : 2*(a.val : ZMod (2*f.q))+2*f.p = 0 := by
    linear_combination 2*hcast+(n : ZMod (2*f.q))*hN
  change (f.q : ZMod (2*f.q))-1-(2*(a.val : ZMod (2*f.q))+f.q-1-m.val) =
    (((m.val+2*f.p)%(2*f.q) : ℕ) : ZMod (2*f.q))
  rw [ZMod.natCast_mod]
  push_cast
  linear_combination -hc

end HarperSquare.ProveCircuit
