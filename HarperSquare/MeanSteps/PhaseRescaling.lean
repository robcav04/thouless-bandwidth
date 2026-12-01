import HarperSquare.ProveWalk.LogarithmicArea

/-! Remark 6.3, first sentence: a fixed nonzero first phase is
absorbed in the north parameter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HarperSquare.MeanSteps

def normalizedPhases (phases : ℕ → ℂ) (j : ℕ) : ℂ := phases j / phases 0

lemma normalizedPhases_zero (phases : ℕ → ℂ) (hc : phases 0 ≠ 0) :
    normalizedPhases phases 0 = 1 := div_self hc

lemma normalizedPhases_ne_zero (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n → phases j ≠ 0) (hc : phases 0 ≠ 0) :
    ∀ j, j < n → normalizedPhases phases j ≠ 0 :=
  fun j hj => div_ne_zero (hp j hj) hc

lemma normalized_phase_parameter (phases : ℕ → ℂ) (hc : phases 0 ≠ 0)
    (j : ℕ) (η : ℂ) : normalizedPhases phases j * (phases 0*η) = phases j*η := by
  unfold normalizedPhases
  field_simp

/-- The two logarithmic differentials agree under θ=cη, including
induced parameter dependence of a node chart. -/
lemma area_rescale_parameter (η gain : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (c : ℂ) (hc : c ≠ 0) (hη : DifferentiableAt ℂ η p) :
    ProveWalk.areaCoefficient (fun s => c*η s) gain p =
      ProveWalk.areaCoefficient η gain p := by
  have hd := hη.hasFDerivAt.const_mul c
  unfold ProveWalk.areaCoefficient
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

end HarperSquare.MeanSteps
