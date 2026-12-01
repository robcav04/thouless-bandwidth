import HarperSquare.ProveWalk.IntervalTimeChain

/-! Proposition 6.5, Step 3: integrate a finite collection
of elapsed-time rates, then concatenate the original momentum pieces. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma sum_piece_time {ι : Type*} [Fintype ι] (n : ℕ) (t : Fin (n+1) → ℝ)
    (hmono : Monotone t) (rate : Fin n → ι → ℝ → ℂ) (total : ℝ → ℂ)
    (hr : ∀ i j, ContinuousOn (rate i j) (Icc (t i.castSucc) (t i.succ)))
    (htotal : ContinuousOn total (Icc (t 0) (t (Fin.last n))))
    (hsum : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) → ∑ j, rate i j s = total s) :
    (∑ i, ∑ j, ∫ s in t i.castSucc..t i.succ, rate i j s) =
      ∫ s in t 0..t (Fin.last n), total s := by
  classical
  calc
    _ = ∑ i : Fin n, ∫ s in t i.castSucc..t i.succ, total s := by
      apply Finset.sum_congr rfl
      intro i _
      have hle : t i.castSucc ≤ t i.succ := hmono (by change i.val ≤ i.val+1; omega)
      have hi : ∀ j ∈ (Finset.univ : Finset ι),
          IntervalIntegrable (rate i j) volume (t i.castSucc) (t i.succ) :=
        fun j _ => ContinuousOn.intervalIntegrable_of_Icc hle (hr i j)
      rw [← intervalIntegral.integral_finsetSum hi]
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [Finset.mem_univ, Finset.sum_filter, Finset.sum_const_zero, if_true]
      exact hsum i s (by simpa only [uIcc_of_le hle] using hs)
    _ = _ := interval_time_chain total n t hmono htotal

end HarperSquare.ProveWalk
