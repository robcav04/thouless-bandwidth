import HarperSquare.EnergyAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open scoped ComplexConjugate
open Matrix
namespace HarperSquare.StopProofs

lemma phase_nat_mul (a : ℝ) (n : ℕ) : phase (n*a) = phase a^n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma phase_add (a b : ℝ) : phase (a+b) = phase a*phase b := by
  simp [phase, add_mul, Complex.exp_add]

lemma oddLift_odd (f : Flux) : Odd (oddLift f) := by
  unfold oddLift
  split_ifs with h
  · exact h
  · have hp : Even f.p := Nat.not_odd_iff_even.mp h
    have hq : Odd f.q := (f.reduced.coprime_dvd_left hp.two_dvd).odd_of_left
    exact hp.add_odd hq

lemma reciprocity_power (f : Flux) : reciprocityPhase f^f.q = -1 := by
  have hq : (f.q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
  have he : (f.q:ℝ)*(-Real.pi*oddLift f/f.q) = -(oddLift f*Real.pi) := by
    field_simp
    <;> ring
  rw [reciprocityPhase, ← phase_nat_mul, he]
  unfold phase
  have harg : (-(oddLift f*Real.pi):ℝ)*Complex.I =
      (oddLift f:ℂ)*(-((Real.pi:ℂ)*Complex.I)) := by push_cast; ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I, (oddLift_odd f).neg_one_pow]

lemma reciprocity_square (f : Flux) : reciprocityPhase f^2 * omega f = 1 := by
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
  unfold reciprocityPhase
  rw [← phase_nat_mul]
  unfold omega
  rw [← phase_add]
  unfold frequency oddLift
  norm_num only [Nat.cast_ofNat]
  split_ifs
  · have he : (2:ℝ)*(-Real.pi*f.p/f.q) + 2*Real.pi*(f.p/f.q) = 0 := by ring
    rw [he]
    simp [phase]
  · have he : (2:ℝ)*(-Real.pi*(f.p+f.q)/f.q) + 2*Real.pi*(f.p/f.q) = -(2*Real.pi) := by
      push_cast
      field_simp
      <;> ring
    push_cast
    rw [he]
    unfold phase
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

lemma flip_inverse (d y : ℂ) (hd : d ≠ 0) (hy : y ≠ 0) :
    (!![0,-d*y;1,0] : Mat₂ ℂ)⁻¹ = !![0,1;-(d*y)⁻¹,0] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hy] <;> field_simp

lemma row_flip (w d u z y : ℂ) (hd : d ≠ 0) (hu : u ≠ 0)
    (hz : z ≠ 0) (hy : y ≠ 0) (hw : d^2*w = 1) :
    rowOver w u⁻¹ (d/z) y 0 = d •
      ((!![0,-d*(w*y);1,0] : Mat₂ ℂ) * rowOver w u z y 0 *
        (!![0,-d*y;1,0] : Mat₂ ℂ)⁻¹) := by
  rw [flip_inverse d y hd hy]
  have hw' : w = (d^2)⁻¹ := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hd))
    rw [hw, mul_inv_cancel₀ (pow_ne_zero 2 hd)]
  subst w
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowOver, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, div_eq_mul_inv] <;>
    field_simp <;> ring

end HarperSquare.StopProofs
