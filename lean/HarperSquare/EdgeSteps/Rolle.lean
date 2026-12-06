import HarperSquare.EdgeSteps.EnergyPrerequisites

noncomputable section
namespace HarperSquare.EdgeSteps

/-- The earlier cut-path Rolle exhaustion, used in Proposition 9.2,
Step 2e. This is the same low-level result as `prop1_rolle_count`,
available before the exterior representation is assembled. -/
lemma rolle_count (f : Flux) :
    ∃ e : Fin f.q ↪o ℝ, (∀ i, (P f).eval (e i) = 0) ∧
    ∃ c : Fin (f.q-1) ↪o ℝ,
      (∀ i, e ⟨i.val, by have := i.isLt; omega⟩ < c i ∧
        c i < e ⟨i.val+1, by have := i.isLt; omega⟩) ∧
      (∀ E, (P f).derivative.eval E = 0 ↔ E ∈ Set.range c) ∧
      (∀ i, (P f).derivative.derivative.eval (c i) ≠ 0) ∧
      (P f).derivative.natDegree = f.q-1 ∧ (P f).derivative.Splits := by
  exact rolle_count_of_roots f (prop1_polynomial f).2.1 (path_centre_simple f)

end HarperSquare.EdgeSteps
