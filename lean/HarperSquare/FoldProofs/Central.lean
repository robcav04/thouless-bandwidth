import HarperSquare.EnergyPath

noncomputable section
open Matrix Polynomial
namespace HarperSquare.FoldProofs

theorem chi_nonzero_of_even (f : Flux) (hq : Even f.q) : chi f ≠ 0 := by
  obtain ⟨m, hm⟩ := hq
  have hchi : chi f = (-1:ℝ)^m := by
    unfold chi
    rw [hm]
    push_cast
    convert Real.cos_nat_mul_pi m using 1 <;> congr 1 <;> ring
  rw [hchi]
  exact pow_ne_zero _ (by norm_num)

theorem path_det_recurrence (n : ℕ) (w : ℕ → ℝ) :
    (weightedPath (n+2) w).det =
      -(w 1)^2 * (weightedPath n (fun j => w (j+2))).det := by
  let A := weightedPath (n+2) w
  let B := A.submatrix Fin.succ (1 : Fin (n+2)).succAbove
  have hrow : ∀ j : Fin (n+2), j ≠ 1 → A 0 j = 0 := by
    intro j hj
    have hv : j.val ≠ 1 := by intro h; exact hj (Fin.ext h)
    simp [A, weightedPath, hv]
  have hcol : ∀ i : Fin (n+1), i ≠ 0 → B i 0 = 0 := by
    intro i hi
    have hv : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    simp [B, A, Matrix.submatrix_apply, weightedPath, Fin.succAbove, hv]
  have htail : B.submatrix Fin.succ Fin.succ =
      weightedPath n (fun j => w (j+2)) := by
    ext i j
    simp [B, A, Matrix.submatrix_apply, Fin.succ_succAbove_one, weightedPath]
  have hb : B.det = w 1 * (weightedPath n (fun j => w (j+2))).det := by
    rw [det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n+1))]
    · simp [B, A, Matrix.submatrix_apply, weightedPath, Fin.succAbove, htail]
    · intro i _ hi
      rw [hcol i hi]
      ring
    · simp
  change A.det = _
  rw [det_succ_row_zero, Finset.sum_eq_single (1 : Fin (n+2))]
  · change (-1:ℝ)^1 * A 0 1 * B.det = _
    rw [hb]
    simp [A, weightedPath]
    ring
  · intro j _ hj
    rw [hrow j hj]
    ring
  · simp

theorem path_det_even (m : ℕ) (w : ℕ → ℝ) :
    (weightedPath (2*m) w).det =
      (-1:ℝ)^m * (∏ j ∈ Finset.range m, w (2*j+1))^2 := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, path_det_recurrence, ih,
      Finset.prod_range_succ']
    simp only [pow_succ]
    have he : (fun j : ℕ => w (2*j+1+2)) = (fun j => w (2*(j+1)+1)) := by
      funext j
      congr 1
    simp_rw [he]
    ring

theorem odd_chord_product (f : Flux) (m : ℕ) (hqm : f.q = 2*m) :
    (∏ j ∈ Finset.range m, chord f (2*j+1)) = 2 := by
  have hm : 0 < m := by have := f.q_pos; omega
  have hp : IsPrimitiveRoot (omega f^2) m :=
    IsPrimitiveRoot.pow f.q_pos (omega_primitive f) hqm
  have hhalf : omega f^m = -1 := by
    have hs : (omega f^m)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm m 2, ← hqm]
      exact (omega_primitive f).pow_eq_one
    have hn : omega f^m ≠ 1 := (omega_primitive f).pow_ne_one_of_pos_of_lt
      (Nat.ne_of_gt hm) (by omega)
    exact (sq_eq_one_iff.mp hs).resolve_left hn
  have h := X_pow_sub_C_eq_prod hp hm (α := omega f) (a := omega f^m) rfl
  have he := congrArg (Polynomial.eval 1) h
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod,
    eval_mul, hhalf] at he
  have hprod : (∏ j ∈ Finset.range m, (1-omega f^(2*j+1))) = (2:ℂ) := by
    have hpowers (j : ℕ) : (omega f^2)^j*omega f = omega f^(2*j+1) := by
      rw [← pow_mul, pow_succ]
    simp_rw [hpowers] at he
    norm_num at he ⊢
    exact he.symm
  simpa only [norm_prod, chord, Complex.norm_ofNat] using congrArg norm hprod

theorem central_value (f : Flux) (hq : Even f.q) : (P f).eval 0 = 4*chi f := by
  obtain ⟨m, hqm⟩ : ∃ m, f.q = 2*m := by
    obtain ⟨m, hm⟩ := hq
    exact ⟨m, by omega⟩
  have hchi : chi f = (-1:ℝ)^m := by
    unfold chi
    rw [hqm]
    push_cast
    convert Real.cos_nat_mul_pi m using 1 <;> congr 1 <;> ring
  have hpath : openPath f = weightedPath f.q (chord f) := rfl
  rw [P, eval_charpoly, scalar_apply]
  simp only [Matrix.diagonal_zero, zero_sub]
  rw [det_neg, Fintype.card_fin, hq.neg_one_pow,
    one_mul, hpath, hqm, path_det_even, odd_chord_product f m hqm, hchi]
  ring

end HarperSquare.FoldProofs
