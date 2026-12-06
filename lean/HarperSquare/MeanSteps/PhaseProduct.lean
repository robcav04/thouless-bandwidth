import HarperSquare.MeanSteps.AxialFoundation
import HarperSquare.MeanSteps.PhaseRescaling

/-! Remark 6.3: θ=φ₀η preserves the full transfer product and
both output channels, hence transports nodes and their surviving gain. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HarperSquare.MeanSteps
open Preprint

lemma axialProduct_rescale (phases : ℕ → ℂ) (hc : phases 0 ≠ 0)
    (n : ℕ) (a b η : ℂ) :
    axialProduct (normalizedPhases phases) n a b (phases 0*η) =
      axialProduct phases n a b η := by
  unfold axialProduct
  congr 1
  funext j
  rw [normalized_phase_parameter phases hc]

lemma axial_node_gain_rescale (phases : ℕ → ℂ) (hc : phases 0 ≠ 0)
    (n : ℕ) (a b η : ℂ) :
    ((phases 0*η ≠ 0 ∧
      (axialProduct (normalizedPhases phases) n a b (phases 0*η)) 0 1 = 0) ↔
        (η ≠ 0 ∧ (axialProduct phases n a b η) 0 1 = 0)) ∧
    (axialProduct (normalizedPhases phases) n a b (phases 0*η)) 1 1 =
      (axialProduct phases n a b η) 1 1 := by
  rw [axialProduct_rescale phases hc]
  simp [mul_ne_zero_iff,hc]

end HarperSquare.MeanSteps

