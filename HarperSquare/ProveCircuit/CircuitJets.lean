import HarperSquare.ProveCircuit.CircuitInitial
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Preorder.Finite

/-! Sorting stopped jets and identifying their reversal in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open Set Filter
namespace HarperSquare.ProveCircuit

/-- The preprint's initial ordering is lexicographic in stopped phase and
first-order phase slope. Sorting these distinct jets supplies the finite ranks. -/
lemma sort_stopped_jets {ι : Type*} [Fintype ι] (N : ℕ) (hN : Fintype.card ι = N)
    (A D : ι → ℝ) (hinj : Function.Injective (fun j => (A j,D j))) :
    ∃ e : Fin N ≃ ι,
      Monotone (fun j => A (e j)) ∧
      (∀ i j, i < j → A (e i) = A (e j) → D (e i) < D (e j)) := by
  classical
  let jets : ι → ℝ ×ₗ ℝ := fun j => toLex (A j,D j)
  have hj : Function.Injective jets := fun i j h => hinj (congrArg ofLex h)
  letI : LinearOrder ι := LinearOrder.lift' jets hj
  let e : Fin N ≃o ι := Fintype.orderIsoFinOfCardEq ι hN
  have hm : StrictMono (fun j => jets (e j)) := by
    intro i j hij
    exact e.strictMono hij
  refine ⟨e.toEquiv,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with he | hl
    · simp [he]
    · have hh := Prod.Lex.toLex_lt_toLex'.mp (hm hl)
      exact hh.1
  · intro i j hij he
    exact (Prod.Lex.toLex_lt_toLex'.mp (hm hij)).2 he

lemma phase_jets_strictMono (q : ℕ) (Θ : ℝ) (A D : Fin (2*q) → ℝ)
    (hA : ∀ m, A m = if m.val < q then Θ else Θ+Real.pi)
    (hD : ∀ i j, i < j → (i.val < q ↔ j.val < q) → D i < D j) :
    StrictMono (fun m => toLex (A m,D m)) := by
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  by_cases hi : i.val < q <;> by_cases hj : j.val < q
  · exact Or.inr ⟨by rw [hA,hA,if_pos hi,if_pos hj],hD i j hij (by simp [hi,hj])⟩
  · apply Or.inl
    rw [hA,hA,if_pos hi,if_neg hj]
    linarith [Real.pi_pos]
  · have : i.val < j.val := hij
    omega
  · exact Or.inr ⟨by rw [hA,hA,if_neg hi,if_neg hj],hD i j hij (by simp [hi,hj])⟩

/-- Two strictly ordered finite lists of stopped phase jets can only match
rank for rank. This fixes the returning zero-stop labels in Proposition 7.1. -/
lemma finite_jet_matching {N : ℕ} (A D B E : Fin N → ℝ)
    (hA : StrictMono (fun m => toLex (A m,D m)))
    (hB : StrictMono (fun m => toLex (B m,E m))) (P : Fin N → Fin N)
    (hphase : ∀ m, B m = A (P m)) (hslope : ∀ m, E m = D (P m)) : P = id := by
  have he (m : Fin N) : toLex (B m,E m) = toLex (A (P m),D (P m)) := by
    rw [hphase,hslope]
  have hm : StrictMono P := by
    intro i j hij
    by_contra hn
    have hh := hA.monotone (le_of_not_gt hn)
    rw [← he,← he] at hh
    exact (not_le_of_gt (hB hij)) hh
  exact hm.eq_id

end HarperSquare.ProveCircuit
