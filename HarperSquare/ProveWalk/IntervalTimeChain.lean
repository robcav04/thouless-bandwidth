import HarperSquare.ProveWalk.ScalarTimeIntervals

/-! Lemma 6.4(i) and Proposition 6.5, Step 3: a finite
monotone path subdivision preserves its elapsed-time integral.
Repeated subdivision points are allowed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma interval_time_chain (rate : ℝ → ℂ) (n : ℕ) :
    ∀ t : Fin (n+1) → ℝ, Monotone t →
      ContinuousOn rate (Icc (t 0) (t (Fin.last n))) →
      (∑ i : Fin n, ∫ s in t i.castSucc..t i.succ, rate s) =
        ∫ s in t 0..t (Fin.last n), rate s := by
  induction n with
  | zero =>
    intro t _ _
    simp
  | succ n ih =>
    intro t hmono hcont
    let u : Fin (n+1) → ℝ := fun i => t i.castSucc
    have hmonoU : Monotone u := by
      intro i j hij
      exact hmono hij
    have hfirst : t 0 ≤ t (Fin.last n).castSucc := hmono (Fin.zero_le _)
    have hlast : t (Fin.last n).castSucc ≤ t (Fin.last (n+1)) := hmono (Fin.le_last _)
    have hprefix : ContinuousOn rate (Icc (u 0) (u (Fin.last n))) :=
      hcont.mono (fun s hs => ⟨hs.1,hs.2.trans hlast⟩)
    have hedge : ContinuousOn rate (Icc (t (Fin.last n).castSucc) (t (Fin.last (n+1)))) :=
      hcont.mono (fun s hs => ⟨hfirst.trans hs.1,hs.2⟩)
    have hI₁ : IntervalIntegrable rate volume (t 0) (t (Fin.last n).castSucc) :=
      ContinuousOn.intervalIntegrable_of_Icc hfirst hprefix
    have hI₂ : IntervalIntegrable rate volume (t (Fin.last n).castSucc) (t (Fin.last (n+1))) :=
      ContinuousOn.intervalIntegrable_of_Icc hlast hedge
    rw [Fin.sum_univ_castSucc]
    have hrec := ih u hmonoU hprefix
    simp only [u, Fin.castSucc_succ] at hrec
    rw [hrec]
    exact intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂

end HarperSquare.ProveWalk

