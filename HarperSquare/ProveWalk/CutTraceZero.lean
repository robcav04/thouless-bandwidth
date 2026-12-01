import HarperSquare.Core

/-! Lemma 5.2: at either channel the first cancelled-bond
row vanishes, so the period trace vanishes. This elementary clause is
proved here to keep the reflection assembly before Interfaces. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma ordered_eq_zero_of_first {F : Type*} [Field F] (A : ℕ → Mat₂ F)
    (hA : A 0 = 0) (n : ℕ) (hn : 0 < n) : ordered A n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [ordered,hA]
    | succ n ih =>
      change A (n+1)*ordered A (n+1) = 0
      rw [ih (by omega),mul_zero]

lemma trace_at_channels (f : Flux) (z : ℂ) :
    D f Complex.I z = 0 ∧ D f (-Complex.I) z = 0 := by
  have hfirst : ∀ u : ℂ, u+u⁻¹ = 0 → Frow f u z (-1) 0 = 0 := by
    intro u hu
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Frow,rowOver,div_eq_mul_inv,hu]
  constructor
  · unfold D transfer
    rw [ordered_eq_zero_of_first _ (hfirst _ (by simp)) _ f.q_pos]
    simp
  · unfold D transfer
    rw [ordered_eq_zero_of_first _ (hfirst _ (by simp)) _ f.q_pos]
    simp

end HarperSquare.ProveWalk
