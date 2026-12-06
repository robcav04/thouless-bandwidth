import HarperSquare.EnergyAlgebra

noncomputable section
open Matrix
open Polynomial
namespace HarperSquare.RowProofs

theorem star_eq_inv_of_norm_one (y : ℂ) (hy : ‖y‖ = 1) : star y = y⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]
  norm_num

theorem omega_norm_one (f : Flux) : ‖omega f‖ = 1 := by
  simp [omega, phase, Complex.norm_exp]

theorem ordered_det (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    (ordered A n).det = ∏ j ∈ Finset.range n, (A j).det := by
  induction n with
  | zero => simp [ordered]
  | succ n ih => simp [ordered, Matrix.det_mul, ih, Finset.prod_range_succ, mul_comm]

theorem row_det (f : Flux) (u z Y : ℂ) (j : ℕ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) :
    (Frow f u z Y j).det = (1+omega f^j*Y)*(1+(omega f^j*Y)⁻¹) := by
  have hy : omega f^j*Y ≠ 0 := mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hY
  simp only [Frow, rowOver, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let y := omega f^j*Y
  change ((u+u⁻¹)/z)*((u+u⁻¹)*z)-(u-y/u)*(u-y⁻¹/u) = (1+y)*(1+y⁻¹)
  have hy' : y ≠ 0 := hy
  field_simp [hu, hz, hy']
  <;> ring

theorem root_denominators (ω Y : ℂ) (n : ℕ) (hω : IsPrimitiveRoot ω n)
    (hn : 0 < n) :
    (∏ j ∈ Finset.range n, (1+ω^j*Y)) = 1+(-1:ℂ)^(n+1)*Y^n := by
  have hp := X_pow_sub_C_eq_prod hω hn (rfl : (-Y)^n = (-Y)^n)
  have he := congrArg (Polynomial.eval (1:ℂ)) hp
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod, one_pow, mul_neg, sub_neg_eq_add] at he
  rw [← he]
  rw [neg_pow, pow_succ]
  ring

theorem full_denominators (f : Flux) (Y : ℂ) :
    (∏ j ∈ Finset.range f.q, (1+omega f^j*Y)) = 1+relativeWrap f Y :=
  root_denominators _ _ _ (omega_primitive f) f.q_pos

theorem inverse_denominators (f : Flux) (Y : ℂ) :
    (∏ j ∈ Finset.range f.q, (1+(omega f^j*Y)⁻¹)) =
      1+(relativeWrap f Y)⁻¹ := by
  simpa [relativeWrap, mul_inv, ← inv_pow, mul_comm] using
    root_denominators (omega f)⁻¹ Y⁻¹ f.q (omega_primitive f).inv f.q_pos

theorem ordered_succ_right (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    ordered A (n+1) = ordered (fun j => A (j+1)) n * A 0 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    change A (n+1)*ordered A (n+1) =
      (A (n+1)*ordered (fun j => A (j+1)) n)*A 0
    rw [ih, mul_assoc]

theorem ordered_transpose (A B : ℕ → Mat₂ ℂ) (n : ℕ)
    (h : ∀ j < n, (A j).transpose = B (n-1-j)) :
    (ordered A n).transpose = ordered B n := by
  induction n generalizing A B with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, Matrix.transpose_mul, ordered_succ_right B]
    have hl : (A n).transpose = B 0 := by simpa using h n (by omega)
    rw [hl, ih A (fun j => B (j+1))]
    intro j hj
    rw [h j (by omega)]
    congr 1
    omega

theorem omega_complement (f : Flux) (j : ℕ) (hj : j ≤ f.q) :
    omega f^(f.q-j) = (omega f^j)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le hj, (omega_primitive f).pow_eq_one]

theorem row_transpose (f : Flux) (u z : ℂ) (j : ℕ) (hj : j ≤ f.q) :
    (Frow f u z (-1) j).transpose = Frow f u z (-1) (f.q-j) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Frow, rowOver, omega_complement f j hj]

theorem open_symmetric (f : Flux) (u z : ℂ) : (O f u z).transpose = O f u z := by
  unfold O openOver
  rw [Matrix.transpose_smul]
  congr 1
  apply ordered_transpose
  intro j hj
  change (Frow f u z (-1) (j+1)).transpose = Frow f u z (-1) (f.q-1-1-j+1)
  rw [row_transpose f u z (j+1) (by omega)]
  change Frow f u z (-1) (f.q-(j+1)) = Frow f u z (-1) (f.q-1-1-j+1)
  congr 1
  omega

theorem open_denominators (f : Flux) :
    (∏ j ∈ Finset.range (f.q-1), (1-omega f^(j+1))) = (f.q:ℂ) := by
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hω : IsPrimitiveRoot (omega f) ((f.q-1)+1) := by
    simpa [hq] using omega_primitive f
  simpa only [← Nat.cast_add_one, hq] using hω.prod_one_sub_pow_eq_order

theorem open_det (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (O f u z).det = 1 := by
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt f.q_pos
  have hqn : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hω : IsPrimitiveRoot (omega f)⁻¹ ((f.q-1)+1) := by
    simpa [hqn] using (omega_primitive f).inv
  have hi : (∏ j ∈ Finset.range (f.q-1), (1-(omega f^(j+1))⁻¹)) = (f.q:ℂ) := by
    simpa only [inv_pow, ← Nat.cast_add_one, hqn] using hω.prod_one_sub_pow_eq_order
  unfold O openOver
  rw [Matrix.det_smul, ordered_det]
  change ((f.q:ℂ)⁻¹)^2 *
    (∏ j ∈ Finset.range (f.q-1), (Frow f u z (-1) (j+1)).det) = 1
  simp only [Fintype.card_fin, row_det f u z (-1) _ hu hz (by norm_num),
    mul_neg_one, inv_neg, ← sub_eq_add_neg, Finset.prod_mul_distrib,
    open_denominators, hi]
  field_simp

theorem open_trace (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    D f u z = (f.q:ℂ)*r u*S f u z := by
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt f.q_pos
  have hqn : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have ho : ordered (fun j => Frow f u z (-1) (j+1)) (f.q-1) =
      (f.q:ℂ) • O f u z := by
    simp [O, openOver, Frow, smul_smul, hq]
  have hs : (O f u z) 1 0 = (O f u z) 0 1 :=
    congrFun (congrFun (open_symmetric f u z) 0) 1
  unfold D transfer
  conv_lhs => rw [← hqn, ordered_succ_right]
  rw [ho, smul_mul, Matrix.trace_smul]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Frow, rowOver, hs, S, r]
  <;> ring

theorem rapidity_controls (k : ℝ) (hk : Real.sin k ≠ 0) :
    (rapidity k : ℂ) ≠ 0 ∧ r (rapidity k) ≠ 0 ∧
      1+(rapidity k : ℂ)^2 ≠ 0 ∧ ‖r (rapidity k)‖ = 2/|Real.sin k| := by
  have hs : Real.sin (k/2) ≠ 0 := by
    intro h
    apply hk
    rw [show k = 2*(k/2) by ring, Real.sin_two_mul, h]
    ring
  have hc : Real.cos (k/2) ≠ 0 := by
    intro h
    apply hk
    rw [show k = 2*(k/2) by ring, Real.sin_two_mul, h]
    ring
  have hu : rapidity k ≠ 0 := div_ne_zero hc hs
  have hr : rapidity k + (rapidity k)⁻¹ = 2/Real.sin k := by
    have hsin : Real.sin k = 2*Real.sin (k/2)*Real.cos (k/2) := by
      rw [show k = 2*(k/2) by ring, Real.sin_two_mul]
      ring
    rw [rapidity, inv_div, hsin]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  have hr' : r (rapidity k) = ((2/Real.sin k : ℝ) : ℂ) := by
    simpa [r] using congrArg Complex.ofReal hr
  refine ⟨by exact_mod_cast hu, ?_, ?_, ?_⟩
  · rw [hr']
    exact_mod_cast (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hk)
  · have hp : (0 : ℝ) < 1 + rapidity k ^ 2 := by positivity
    exact_mod_cast ne_of_gt hp
  · rw [hr']
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    norm_num

end HarperSquare.RowProofs
