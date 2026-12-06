import HarperSquare.LayerProofs.Norms
import HarperSquare.LayerProofs.Exchanges

noncomputable section
open scoped Matrix.Norms.L2Operator
open Finset
namespace HarperSquare.LayerProofs

theorem ordered_norm_prod (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    ‖ordered A n‖ ≤ ∏ j ∈ range n, ‖A j‖ := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, prod_range_succ]
    calc
      _ ≤ ‖A n‖*‖ordered A n‖ := norm_mul_le _ _
      _ ≤ ‖A n‖*(∏ j ∈ range n, ‖A j‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

end HarperSquare.LayerProofs
