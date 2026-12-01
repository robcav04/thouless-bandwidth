import HarperSquare.Energy
import HarperSquare.EnergyPeriodic.ChordLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Finset Polynomial
namespace HarperSquare.LayerProofs

theorem harmonic_estimate (n : ℕ) :
    (∑ j ∈ range n, (1:ℝ)/(j+1)) ≤ 1+Real.log (n+1)-1/(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h₁ : (0:ℝ) < n+1 := by positivity
    have h₂ : (0:ℝ) < n+2 := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne', inv_div] at hl
    have he : (1:ℝ)-(n+1)/(n+2) = 1/(n+2) := by field_simp; ring
    rw [he] at hl
    rw [sum_range_succ]
    push_cast at ih ⊢
    simp only [add_assoc, one_add_one_eq_two] at *
    linarith

theorem sum_primitive_powers {q : ℕ} {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ q) (hη : IsPrimitiveRoot η q) (F : ℂ → ℝ) :
    (∑ j ∈ range q, F (ζ^j)) = ∑ j ∈ range q, F (η^j) := by
  have he := (hζ.nthRoots_eq (α := (1:ℂ)) (one_pow q)).symm.trans
    (hη.nthRoots_eq (α := (1:ℂ)) (one_pow q))
  have hh := congrArg (fun m : Multiset ℂ => (m.map F).sum) he
  simpa only [sum_eq_multiset_sum, range_val, Multiset.map_map, Function.comp_def, mul_one] using hh

theorem omit_zero (q : ℕ) (hq : 0 < q) (ζ : ℂ) :
    (∑ j ∈ range q, ‖1-ζ^j‖⁻¹) = ∑ j ∈ range (q-1), ‖1-ζ^(j+1)‖⁻¹ := by
  conv_lhs => rw [← Nat.sub_add_cancel hq, sum_range_succ']
  simp

end HarperSquare.LayerProofs
