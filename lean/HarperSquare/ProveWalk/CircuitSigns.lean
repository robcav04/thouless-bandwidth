import HarperSquare.ProveWalk.CircuitTurns
import Mathlib.Topology.Order.IntermediateValue

/-! Proposition 7.3 Step 3, using Proposition 7.1:
the sign of the signed time slope is constant along a physical branch, and the q successive
ranks in a complete circuit are distinct. -/
set_option autoImplicit false
noncomputable section
open Set
namespace HarperSquare.ProveWalk

lemma continuous_nonzero_positive (v : ℝ → ℝ) (hc : Continuous v)
    (hne : ∀ k, v k ≠ 0) (a : ℝ) (ha : 0 < v a) : ∀ k, 0 < v k := by
  intro k
  by_contra hk
  obtain ⟨b,hb⟩ := intermediate_value_univ k a hc ⟨le_of_not_gt hk,ha.le⟩
  exact hne b hb

lemma PhysicalCircuitData.speed_positive {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (a : ℝ) (ha : 0 < C.speed m a) : ∀ k, 0 < C.speed m k :=
  continuous_nonzero_positive (C.speed m)
    (continuous_iff_continuousAt.mpr (fun k => (C.charts m k).2.1.continuousAt))
    (fun k => (C.charts m k).2.2.2.1) a ha

lemma PhysicalCircuitData.rank_return_divides {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (n : ℕ) (he : (Preprint.rankMonodromy f)^[n] m = m) : f.q ∣ n := by
  apply (C.turn_period m n).mp
  intro k
  simpa only [he] using C.turn_iterate m n k

lemma PhysicalCircuitData.rank_turns_injective {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) : Function.Injective (fun i : Fin f.q => (Preprint.rankMonodromy f)^[i.val] m) := by
  have haux (i j : Fin f.q) (hle : i.val ≤ j.val)
      (he : (Preprint.rankMonodromy f)^[i.val] m = (Preprint.rankMonodromy f)^[j.val] m) : i = j := by
    have hreturn : (Preprint.rankMonodromy f)^[j.val-i.val]
        ((Preprint.rankMonodromy f)^[i.val] m) = (Preprint.rankMonodromy f)^[i.val] m := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hle]
      exact he.symm
    have hd := C.rank_return_divides _ _ hreturn
    have hz : j.val-i.val = 0 := by
      by_contra hne
      have hq := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      omega
    apply Fin.ext
    omega
  intro i j he
  rcases le_total i.val j.val with hle | hle
  · exact haux i j hle he
  · exact (haux j i hle he.symm).symm

end HarperSquare.ProveWalk
