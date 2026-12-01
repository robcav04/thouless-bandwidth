import HarperSquare.RowProofs.Algebra

noncomputable section
open Matrix
namespace HarperSquare.RowProofs

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_neg (a : ℝ) : phase (-a) = (phase a)⁻¹ := by
  simp [phase, Complex.exp_neg]

theorem phase_ne_zero (a : ℝ) : phase a ≠ 0 := Complex.exp_ne_zero _

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_pi : phase Real.pi = -1 := by
  simpa [phase] using Complex.exp_pi_mul_I

theorem phase_nat_mul (n : ℕ) (a : ℝ) : phase ((n:ℝ)*a) = phase a^n := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add, ih, pow_succ]

theorem phase_two_pi_nat (n : ℕ) : phase (2*Real.pi*n) = 1 := by
  rw [mul_comm (2*Real.pi), phase_nat_mul]
  have hp : phase (2*Real.pi) = 1 := by
    rw [two_mul, phase_add, phase_pi]
    norm_num
  simp [hp]

end HarperSquare.RowProofs
