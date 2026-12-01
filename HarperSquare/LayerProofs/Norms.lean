import HarperSquare.Clock
import HarperSquare.LayerProofs.Chords
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace HarperSquare.LayerProofs

theorem scalar_mul_star (a : ℂ) (ha : ‖a‖ = 1) : a*star a = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

theorem anti_unitary (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (!![0,a;b,0] : Mat₂ ℂ) ∈ unitary (Mat₂ ℂ) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · exact scalar_mul_star a ha
  · exact scalar_mul_star b hb

theorem omega_power_norm (f : Flux) (j : ℕ) : ‖omega f^j‖ = 1 := by
  rw [norm_pow, (omega_primitive f).norm'_eq_one f.q_pos.ne', one_pow]

theorem inverse_chord (f : Flux) (j : ℕ) : ‖1-(omega f^j)⁻¹‖ = chord f j := by
  have hω : omega f^j ≠ 0 := pow_ne_zero _ (omega_ne_zero f)
  have he : (1-(omega f^j)⁻¹)*omega f^j = -(1-omega f^j) := by
    field_simp
    ring
  have hh := congrArg norm he
  simpa only [norm_mul, omega_power_norm f j, mul_one, norm_neg, chord] using hh

theorem chord_positive (f : Flux) (j : ℕ) (hj : 0 < j) (hjq : j < f.q) : 0 < chord f j := by
  apply norm_pos_iff.mpr
  exact sub_ne_zero.mpr (Ne.symm ((omega_primitive f).pow_ne_one_of_pos_of_lt hj.ne' hjq))

theorem row_I (f : Flux) (z : ℂ) (j : ℕ) :
    Frow f Complex.I z (-1) j =
      !![0, Complex.I*(1-omega f^j); Complex.I*(1-(omega f^j)⁻¹), 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Frow, rowOver, Complex.inv_I, div_eq_mul_inv] <;> ring

theorem normalized_exchange_unitary (f : Flux) (z : ℂ) (j : ℕ) (hj : 0 < chord f j) :
    (chord f j:ℂ)⁻¹ • Frow f Complex.I z (-1) j ∈ unitary (Mat₂ ℂ) := by
  rw [row_I]
  have hform : (chord f j:ℂ)⁻¹ •
      (!![0, Complex.I*(1-omega f^j); Complex.I*(1-(omega f^j)⁻¹), 0] : Mat₂ ℂ) =
      !![0, (chord f j:ℂ)⁻¹*(Complex.I*(1-omega f^j));
        (chord f j:ℂ)⁻¹*(Complex.I*(1-(omega f^j)⁻¹)), 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [hform]
  apply anti_unitary
  · simp only [norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hj]
    change (chord f j)⁻¹*chord f j = 1
    exact inv_mul_cancel₀ hj.ne'
  · simp only [norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hj, inverse_chord]
    exact inv_mul_cancel₀ hj.ne'

theorem disk_controls (w : ℂ) (hw : ‖w‖ < 1) :
    1-w ≠ 0 ∧ 1+w ≠ 0 ∧ 1-w^2 ≠ 0 ∧ control w ≠ 0 := by
  have hm : 1-w ≠ 0 := by
    intro h
    have he : w = 1 := by linear_combination -h
    simpa [he] using hw
  have hp : 1+w ≠ 0 := by
    intro h
    have he : w = -1 := by linear_combination h
    simpa [he] using hw
  have hd : 1-w^2 ≠ 0 := by
    have he : 1-w^2 = (1-w)*(1+w) := by ring
    rw [he]
    exact mul_ne_zero hm hp
  refine ⟨hm,hp,hd,?_⟩
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hp) hm

end HarperSquare.LayerProofs
