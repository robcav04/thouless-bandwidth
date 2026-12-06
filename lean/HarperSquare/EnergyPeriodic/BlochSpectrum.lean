import HarperSquare.Foundations.Operator
import HarperSquare.EnergyPeriodic.Transfer
import HarperSquare.EnergyPeriodic.Periodic
import HarperSquare.EnergyPeriodic.SpectralInfrastructure

/-!
# Norm-periodic and Bloch solutions give spectral points

A nonzero recurrence solution whose coordinate norms repeat periodically forces its energy into
the actual operator spectrum: truncating it to a growing interval leaves only four bounded
boundary errors, while its own norm on that interval grows without bound, contradicting a uniform
resolvent bound off the spectrum. This specializes to genuine unit-modulus Bloch solutions and to
energies inside the periodic discriminant strip.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory

namespace AubryAndre

/-- A finite restriction of a formal solution to an integer interval. -/
def intervalCutoff (u : ℤ → ℂ) (a b : ℤ) : State :=
  ∑ n ∈ Finset.Ico a b, lp.single 2 n (u n)

/-- An interval cutoff's coordinates are those of `u` inside `[a,b)`, else `0`. -/
@[simp] theorem intervalCutoff_apply (u : ℤ → ℂ) (a b n : ℤ) :
    intervalCutoff u a b n = if a ≤ n ∧ n < b then u n else 0 := by
  classical
  simp only [intervalCutoff, lp.coeFn_sum, lp.coeFn_single]
  rw [Finset.sum_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_Ico]

/-- The forward cutoff commutator consists of its two boundary values. -/
theorem intervalCutoff_shift_forward (u : ℤ → ℂ) (a b : ℤ) (hab : a < b) :
    shift 1 (intervalCutoff u a b) - intervalCutoff (fun n => u (n + 1)) a b =
      lp.single 2 (a - 1) (u a) - lp.single 2 (b - 1) (u b) := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, shift_apply, intervalCutoff_apply,
    lp.single_apply, Pi.single_apply]
  by_cases ha : n = a - 1
  · subst n
    simp [show ¬a ≤ a - 1 by omega, hab, show a - 1 ≠ b - 1 by omega]
  by_cases hb : n = b - 1
  · subst n
    simp [show a ≤ b - 1 by omega, show b - 1 < b by omega,
      show b - 1 ≠ a - 1 by omega]
  have hi : (a ≤ n + 1 ∧ n + 1 < b) ↔ (a ≤ n ∧ n < b) := by omega
  simp only [hi, ha, hb, if_false, sub_zero]
  split_ifs <;> simp

/-- The backward cutoff commutator consists of its two boundary values. -/
theorem intervalCutoff_shift_backward (u : ℤ → ℂ) (a b : ℤ) (hab : a < b) :
    shift (-1) (intervalCutoff u a b) - intervalCutoff (fun n => u (n - 1)) a b =
      lp.single 2 b (u (b - 1)) - lp.single 2 a (u (a - 1)) := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, shift_apply, intervalCutoff_apply,
    lp.single_apply, Pi.single_apply]
  by_cases ha : n = a
  · subst n
    simp [show ¬a ≤ a + -1 by omega, hab, show a ≠ b by omega,
      sub_eq_add_neg]
  by_cases hb : n = b
  · subst n
    simp [show a ≤ b + -1 by omega, show b + -1 < b by omega,
      show b ≠ a by omega, sub_eq_add_neg]
  have hi : (a ≤ n + -1 ∧ n + -1 < b) ↔ (a ≤ n ∧ n < b) := by omega
  simp only [hi, ha, hb, if_false, sub_zero, sub_eq_add_neg]
  split_ifs <;> simp

/-- Truncating a formal eigenfunction leaves only four boundary errors. -/
theorem intervalCutoff_residual (α lam θ : ℝ) (E : ℂ) (u : ℤ → ℂ)
    (hu : Transfer.IsSolution E (fun n => (potential α lam θ n : ℂ)) u)
    (a b : ℤ) (hab : a < b) :
    almostMathieu α lam θ (intervalCutoff u a b) - E • intervalCutoff u a b =
      (lp.single 2 (a - 1) (u a) - lp.single 2 (b - 1) (u b)) +
      (lp.single 2 b (u (b - 1)) - lp.single 2 a (u (a - 1))) := by
  rw [← intervalCutoff_shift_forward u a b hab, ← intervalCutoff_shift_backward u a b hab]
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, almostMathieu_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, shift_apply,
    intervalCutoff_apply]
  simp only [← sub_eq_add_neg]
  by_cases hn : a ≤ n ∧ n < b
  · simp only [if_pos hn]
    rw [hu n]
    ring
  · simp only [if_neg hn]
    ring

/-- A norm bound for the four boundary errors of a finite restriction. -/
theorem intervalCutoff_residual_norm (α lam θ : ℝ) (E : ℂ) (u : ℤ → ℂ)
    (hu : Transfer.IsSolution E (fun n => (potential α lam θ n : ℂ)) u)
    (a b : ℤ) (hab : a < b) :
    ‖almostMathieu α lam θ (intervalCutoff u a b) - E • intervalCutoff u a b‖ ≤
      ‖u a‖ + ‖u b‖ + (‖u (b - 1)‖ + ‖u (a - 1)‖) := by
  rw [intervalCutoff_residual α lam θ E u hu a b hab]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_sub_le _ _).trans_eq (by simp [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))])
  · exact (norm_sub_le _ _).trans_eq (by simp [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))])

/-- Periodicity of norms iterates through any natural number of periods. -/
theorem norm_periodic_nat_mul (u : ℤ → ℂ) (q : ℕ)
    (hu : ∀ n : ℤ, ‖u (n + q)‖ = ‖u n‖) (a : ℤ) (N : ℕ) :
    ‖u (a + (N : ℤ) * q)‖ = ‖u a‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : a + ((N + 1 : ℕ) : ℤ) * q = (a + (N : ℤ) * q) + q := by
      push_cast
      ring
    rw [heq, hu, ih]

/-- Repeated nonzero values force the norm of longer restrictions to grow. -/
theorem intervalCutoff_norm_sq_lower (u : ℤ → ℂ) (q : ℕ) (hq : 0 < q)
    (hu : ∀ n : ℤ, ‖u (n + q)‖ = ‖u n‖) (a : ℤ) (N : ℕ) :
    (N : ℝ) * ‖u a‖ ^ 2 ≤ ‖intervalCutoff u a (a + (N : ℤ) * q)‖ ^ 2 := by
  classical
  let f : ℕ → ℤ := fun j => a + (j : ℤ) * q
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hfi : Function.Injective f := by
    intro i j hij
    have hm : (i : ℤ) * q = (j : ℤ) * q := add_left_cancel hij
    have heq : (i : ℤ) = j := mul_right_cancel₀ (ne_of_gt hq') hm
    exact_mod_cast heq
  have hsum : ∑ n ∈ (Finset.range N).image f,
      ‖intervalCutoff u a (a + (N : ℤ) * q) n‖ ^ 2 = (N : ℝ) * ‖u a‖ ^ 2 := by
    rw [Finset.sum_image (fun i _ j _ hij => hfi hij)]
    calc
      _ = ∑ _j ∈ Finset.range N, ‖u a‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : (j : ℤ) < N := by exact_mod_cast Finset.mem_range.mp hj
        have hmul : (j : ℤ) * q < (N : ℤ) * q := mul_lt_mul_of_pos_right hj' hq'
        have hleft : a ≤ f j := by
          dsimp [f]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by positivity))
        have hright : f j < a + (N : ℤ) * q := by dsimp [f]; omega
        rw [intervalCutoff_apply, if_pos ⟨hleft, hright⟩]
        rw [show ‖u (f j)‖ = ‖u a‖ from norm_periodic_nat_mul u q hu a j]
      _ = _ := by simp
  have hs := lp.sum_rpow_le_norm_rpow
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (intervalCutoff u a (a + (N : ℤ) * q)) ((Finset.range N).image f)
  have hs' : (∑ n ∈ (Finset.range N).image f,
      ‖intervalCutoff u a (a + (N : ℤ) * q) n‖ ^ 2) ≤
      ‖intervalCutoff u a (a + (N : ℤ) * q)‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  rw [hsum] at hs'
  exact hs'

/-- A nonzero recurrence solution whose coordinate norms are periodic belongs
at its energy to the actual operator spectrum. -/
theorem mem_spectrum_of_norm_periodic_solution (α lam θ : ℝ) (E : ℂ)
    (u : ℤ → ℂ) (hu : Transfer.IsSolution E (fun n => (potential α lam θ n : ℂ)) u)
    (hne : u ≠ 0) (q : ℕ) (hq : 0 < q)
    (hperiod : ∀ n : ℤ, ‖u (n + q)‖ = ‖u n‖) :
    E ∈ spectrum ℂ (almostMathieu α lam θ) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, u a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have hapos : 0 < ‖u a‖ := norm_pos_iff.mpr ha
  let M : ℝ := 2 * (‖u a‖ + ‖u (a - 1)‖)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  by_contra hnot
  obtain ⟨C, hC, hbound⟩ :=
    norm_le_residual_of_not_mem_spectrum (almostMathieu α lam θ) E hnot
  obtain ⟨N, hN⟩ := exists_nat_gt ((C * M) ^ 2 / ‖u a‖ ^ 2 + 1)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  let b : ℤ := a + (N : ℤ) * q
  have hab : a < b := by
    dsimp [b]
    have : (0 : ℤ) < (N : ℤ) * q := mul_pos (by exact_mod_cast hNpos) (by exact_mod_cast hq)
    omega
  have hres := intervalCutoff_residual_norm α lam θ E u hu a b hab
  have hb : ‖u b‖ = ‖u a‖ := norm_periodic_nat_mul u q hperiod a N
  have hb' : ‖u (b - 1)‖ = ‖u (a - 1)‖ := by
    have heq : b - 1 = (a - 1) + (N : ℤ) * q := by dsimp [b]; ring
    rw [heq, norm_periodic_nat_mul u q hperiod (a - 1) N]
  rw [hb, hb'] at hres
  have hres' : ‖almostMathieu α lam θ (intervalCutoff u a b) - E • intervalCutoff u a b‖ ≤ M := by
    dsimp [M]
    linarith
  have hnorm : ‖intervalCutoff u a b‖ ≤ C * M :=
    (hbound _).trans (mul_le_mul_of_nonneg_left hres' hC.le)
  have hlower := intervalCutoff_norm_sq_lower u q hq hperiod a N
  have hlarge : (C * M) ^ 2 < (N : ℝ) * ‖u a‖ ^ 2 := by
    have hdiv : (C * M) ^ 2 / ‖u a‖ ^ 2 < (N : ℝ) := by linarith
    exact (div_lt_iff₀ (sq_pos_of_pos hapos)).mp hdiv
  have hnnonneg := norm_nonneg (intervalCutoff u a b)
  change (N : ℝ) * ‖u a‖ ^ 2 ≤ ‖intervalCutoff u a b‖ ^ 2 at hlower
  nlinarith [mul_nonneg hC.le hM]

/-- Unit-modulus Bloch solutions supply spectral points of the AMO. -/
theorem mem_spectrum_of_bloch_solution (α lam θ : ℝ) (E : ℂ)
    (u : ℤ → ℂ) (hu : Transfer.IsSolution E (fun n => (potential α lam θ n : ℂ)) u)
    (hne : u ≠ 0) (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ = 1)
    (hperiod : ∀ n : ℤ, u (n + q) = z * u n) :
    E ∈ spectrum ℂ (almostMathieu α lam θ) := by
  apply mem_spectrum_of_norm_periodic_solution α lam θ E u hu hne q hq
  intro n
  rw [hperiod, norm_mul, hz, one_mul]

/-- Energies in the periodic discriminant strip are genuine spectral points. -/
theorem mem_realSpectrum_of_discriminant_le (α lam θ E : ℝ) (q : ℕ) (hq : 0 < q)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n)
    (hdisc : |(Periodic.discriminant (E : ℂ)
      (fun n => (potential α lam θ n : ℂ)) q).re| ≤ 2) :
    E ∈ realSpectrum α lam θ := by
  obtain ⟨φ, _, u, hu⟩ :=
    (Periodic.exists_phase_bloch_iff_abs_discriminant_le E (potential α lam θ) q hperiod).mpr hdisc
  exact mem_spectrum_of_bloch_solution α lam θ E u hu.1 hu.2.1 q hq
    (Complex.exp ((φ : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I φ) hu.2.2

end AubryAndre
