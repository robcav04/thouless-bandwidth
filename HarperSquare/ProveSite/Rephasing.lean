import HarperSquare.EnergyAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import HarperSquare.RowProofs.Algebra

/-! Lemma 2.2: retain the diagonal unitary itself from the successive
bond rephasing construction, rather than only its characteristic polynomial. -/
noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.ProveSite

theorem path_diagonal_rephasing (q : ℕ) (hq : 0 < q)
    (M N : Matrix (Fin q) (Fin q) ℂ) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hforward : ∀ i j : Fin q, j.val = i.val+1 → N i j = (‖M i j‖:ℂ))
    (hne : ∀ i j : Fin q, j.val = i.val+1 → M i j ≠ 0)
    (hzero : ∀ i j : Fin q, j.val ≠ i.val+1 → i.val ≠ j.val+1 → M i j = 0 ∧ N i j = 0) :
    ∃ d : Fin q → ℂ, (∀ j, ‖d j‖ = 1) ∧
      (Matrix.diagonal d).conjTranspose * M * Matrix.diagonal d = N := by
  classical
  let c (k : ℕ) : ℂ := M ⟨k%q, Nat.mod_lt _ hq⟩ ⟨(k+1)%q, Nat.mod_lt _ hq⟩
  let d (i : Fin q) : ℂ := ∏ k ∈ Finset.range i.val, ((‖c k‖:ℂ)/c k)
  have hc (k : ℕ) (hk : k+1<q) : c k ≠ 0 := by
    apply hne
    simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k<q by omega)]
  have hd (i : Fin q) : ‖d i‖ = 1 := by
    dsimp [d]
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro k hk
    have hkq : k+1<q := by have := Finset.mem_range.mp hk; have := i.isLt; omega
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr (hc k hkq))]
  have hu (i : Fin q) : star (d i)*d i = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hd]
    norm_num
  have hstep (i j : Fin q) (hij : j.val = i.val+1) :
      d j = d i*((‖M i j‖:ℂ)/M i j) := by
    dsimp [d]
    rw [hij, Finset.prod_range_succ]
    congr 1
    have he : c i.val = M i j := by
      dsimp [c]
      congr 1
      · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
      · apply Fin.ext
        change (i.val+1)%q=j.val
        rw [← hij, Nat.mod_eq_of_lt j.isLt]
    rw [he]
  let D := Matrix.diagonal d
  let A := D.conjTranspose*M*D
  have hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul D hM
  have hentry (i j : Fin q) : A i j = star (d i)*M i j*d j := by
    simp [A, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hf (i j : Fin q) (hij : j.val=i.val+1) : A i j=N i j := by
    rw [hentry, hstep i j hij, hforward i j hij]
    calc
      star (d i)*M i j*(d i*((‖M i j‖:ℂ)/M i j)) =
          (star (d i)*d i)*(M i j*((‖M i j‖:ℂ)/M i j)) := by ring
      _ = (‖M i j‖:ℂ) := by rw [hu]; field_simp [hne i j hij]
  have hAN : A=N := by
    ext i j
    by_cases hij : j.val=i.val+1
    · exact hf i j hij
    by_cases hji : i.val=j.val+1
    · calc
        A i j = star (A j i) := (hA.apply i j).symm
        _ = star (N j i) := by rw [hf j i hji]
        _ = N i j := hN.apply i j
    · rw [hentry, (hzero i j hij hji).1, (hzero i j hij hji).2]
      simp
  exact ⟨d, hd, hAN⟩

theorem cut_sum_entry (f : Flux) (i j : Fin f.q) :
    (cutEast f + cutNorth f) i j =
      if i.val = j.val+1 then 1-omega f^(-((j.val:ℤ)+1)) else 0 := by
  have hle : j.val+1 ≤ f.q := j.isLt
  rcases lt_or_eq_of_le hle with hj | hj
  · simp only [Matrix.add_apply, cutEast, cutNorth, Nat.mod_eq_of_lt hj]
    split_ifs <;> ring
  · have hnot : ¬ i.val = j.val+1 := by have := i.isLt; omega
    have hexp : (j.val:ℤ)+1 = (f.q:ℤ) := by exact_mod_cast hj
    simp [Matrix.add_apply, cutEast, cutNorth, hnot, hexp, _root_.zpow_neg, zpow_natCast,
      (omega_primitive f).pow_eq_one] <;> split_ifs <;> ring

theorem cut_upper_entry (f : Flux) (i j : Fin f.q) (hij : j.val = i.val+1) :
    (cutEast f + cutNorth f + (cutEast f).conjTranspose +
      (cutNorth f).conjTranspose) i j = 1-omega f^j.val := by
  have hji : ¬ i.val = j.val+1 := by omega
  have he : (i.val:ℤ)+1 = (j.val:ℤ) := by exact_mod_cast hij.symm
  have hn : ‖omega f^j.val‖ = 1 := by
    rw [norm_pow, (omega_primitive f).norm'_eq_one f.q_pos.ne', one_pow]
  have hc : star (omega f^j.val) = (omega f^j.val)⁻¹ :=
    RowProofs.star_eq_inv_of_norm_one _ hn
  have hM : cutEast f + cutNorth f + (cutEast f).conjTranspose +
      (cutNorth f).conjTranspose =
      (cutEast f + cutNorth f) + (cutEast f + cutNorth f).conjTranspose := by
    rw [Matrix.conjTranspose_add]
    abel
  rw [hM]
  change (cutEast f+cutNorth f) i j + star ((cutEast f+cutNorth f) j i) = _
  rw [cut_sum_entry, cut_sum_entry]
  simp only [ite_eq_right hji, ite_eq_left hij, zero_add, he, _root_.zpow_neg, zpow_natCast,
    star_sub, star_one, star_inv₀, hc, inv_inv]

theorem cut_rephasing (f : Flux) :
    ∃ d : Fin f.q → ℂ, (∀ j, ‖d j‖ = 1) ∧
      (Matrix.diagonal d).conjTranspose *
        (cutEast f+cutNorth f+(cutEast f).conjTranspose+(cutNorth f).conjTranspose) *
          Matrix.diagonal d = (openPath f).map (algebraMap ℝ ℂ) := by
  let M := cutEast f+cutNorth f+(cutEast f).conjTranspose+(cutNorth f).conjTranspose
  let N := (openPath f).map (algebraMap ℝ ℂ)
  have hM : M.IsHermitian := by
    simpa only [M, Matrix.conjTranspose_add, add_assoc] using
      Matrix.isHermitian_add_transpose_self (cutEast f+cutNorth f)
  have hN : N.IsHermitian := by
    ext i j
    change star ((openPath f j i : ℝ):ℂ) = ((openPath f i j : ℝ):ℂ)
    rw [Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (by simpa using (openPath_hermitian f).apply i j)
  apply path_diagonal_rephasing f.q f.q_pos M N hM hN
  · intro i j hij
    have hji : ¬ i.val = j.val+1 := by omega
    rw [show M i j = 1-omega f^j.val from cut_upper_entry f i j hij]
    simp [N, openPath, hij, hji, chord]
  · intro i j hij
    rw [show M i j = 1-omega f^j.val from cut_upper_entry f i j hij]
    apply sub_ne_zero.mpr
    intro he
    have hd := ((omega_primitive f).pow_eq_one_iff_dvd j.val).mp he.symm
    have hj : 0 < j.val := by omega
    exact (Nat.not_dvd_of_pos_of_lt hj j.isLt) hd
  · intro i j hij hji
    have hzero : M i j = 0 := by
      have hs : M = (cutEast f+cutNorth f)+(cutEast f+cutNorth f).conjTranspose := by
        dsimp [M]
        rw [Matrix.conjTranspose_add]
        abel
      rw [hs]
      change (cutEast f+cutNorth f) i j + star ((cutEast f+cutNorth f) j i) = 0
      rw [cut_sum_entry, cut_sum_entry]
      simp [hij, hji]
    exact ⟨hzero, by simp [N, openPath, hij, hji]⟩

end HarperSquare.ProveSite

