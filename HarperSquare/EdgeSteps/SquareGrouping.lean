import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace HarperSquare.EdgeSteps

/-- The finite square is its diagonal plus the two triangles, grouped by
the positive difference of the indices. This is the grouping used in
Proposition 9.1, Step 3, before cancelling the common constant. -/
lemma square_sum_by_difference {R : Type*} [AddCommGroup R] (F : ℕ → ℕ → R) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j) =
      (∑ j ∈ Finset.range N, F j j) +
        ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (N-(n+1)),
          (F (j+n+1) j+F j (j+n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hexpand : (∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (N+1-(n+1)), (F (j+n+1) j+F j (j+n+1))) =
        (∑ n ∈ Finset.range N,
          ∑ j ∈ Finset.range (N-(n+1)), (F (j+n+1) j+F j (j+n+1))) +
        ∑ n ∈ Finset.range N, (F N (N-1-n)+F (N-1-n) N) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel,Nat.sub_self,Finset.range_zero,Finset.sum_empty,add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hnN := Finset.mem_range.mp hn
      have hd : N+1-(n+1) = (N-(n+1))+1 := by omega
      rw [hd,Finset.sum_range_succ]
      rw [show N-(n+1)+n+1 = N by omega,
        show N-(n+1) = N-1-n by omega]
    have hreflect : (∑ n ∈ Finset.range N, (F N (N-1-n)+F (N-1-n) N)) =
        ∑ j ∈ Finset.range N, (F N j+F j N) := by
      exact Finset.sum_range_reflect (fun j => F N j+F j N) N
    rw [hexpand,hreflect]
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib,ih,Finset.sum_add_distrib]
    abel

end HarperSquare.EdgeSteps
