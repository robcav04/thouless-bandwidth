import HarperSquare.EnergyFourier
import HarperSquare.RowProofs.Unitary
import HarperSquare.RowProofs.Magnetic

/-! Proposition 2.1, second paragraph: signed horizontal cycle and
vertical diagonal product give the four coefficients -1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate
open Matrix Polynomial Finset
namespace HarperSquare.BlockSteps

theorem horizontal_cycle (f : Flux) (a : ℝ) :
    (-blockU f a).det = -phase a := by
  classical
  let k : Fin f.q := ⟨0,f.q_pos⟩
  let d : Fin f.q → ℂ := fun j => if j = k then phase a else 1
  have hzero (i : Fin f.q) : finRotate f.q i = k ↔ i.val+1 = f.q := by
    rw [Fin.ext_iff,RowProofs.rotate_val]
    dsimp only [k]
    by_cases hi : i.val+1 = f.q
    · simp [hi]
    · have hlt : i.val+1 < f.q := by have := i.isLt; omega
      simp [Nat.mod_eq_of_lt hlt,hi]
  have he : blockU f a = (diagonal d).submatrix (finRotate f.q) id := by
    ext i j
    by_cases hj : j = finRotate f.q i
    · subst j
      simp only [submatrix_apply,id_eq,diagonal_apply_eq,d]
      simp only [hzero,blockU,RowProofs.rotate_val,ite_true]
    · have hne : j.val ≠ (i.val+1)%f.q := by
        intro hh
        exact hj (Fin.ext (hh.trans (RowProofs.rotate_val i).symm))
      have hij : finRotate f.q i ≠ j := Ne.symm hj
      simp only [blockU,hne,ite_false,submatrix_apply,id_eq]
      exact (diagonal_apply_ne d hij).symm
  rw [Matrix.det_neg,he,Matrix.det_permute,Matrix.det_diagonal,sign_finRotate]
  have hd : (∏ i, d i) = phase a := by simp [d]
  rw [hd]
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hs : (-1:ℂ)^f.q * (-1)^(f.q-1) = -1 := by
    conv_lhs => lhs; rw [← hq,pow_succ]
    have hh : (-1:ℂ)^(f.q-1)*(-1)^(f.q-1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -hh
  push_cast
  simp only [Fintype.card_fin]
  rw [← mul_assoc,hs]
  ring

theorem vertical_cycle (f : Flux) (b : ℝ) :
    (-blockV f b).det = -phase ((f.q:ℝ)*b) := by
  have hprod : (∏ j ∈ range f.q, -(omega f^j)) = -1 := by
    rw [Finset.prod_neg,Finset.card_range,Finset.prod_pow_eq_pow_sum,
      RowProofs.omega_power_sum,pow_succ]
    have hs : (-1:ℂ)^f.q*(-1)^f.q = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination -hs
  have hmat : -blockV f b = diagonal (fun j : Fin f.q => phase b*(-omega f^j.val)) := by
    rw [blockV_clock]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [northClock,Matrix.smul_apply]
    · simp [northClock,hij]
  rw [hmat,det_diagonal,prod_mul_distrib]
  have hn : (∏ j : Fin f.q, -(omega f^j.val)) = -1 := by
    exact (Fin.prod_univ_eq_prod_range (fun n : ℕ => -(omega f^n)) f.q).trans hprod
  rw [hn]
  simp only [prod_const,card_univ,Fintype.card_fin,← energy_phase_nat_mul]
  ring

end HarperSquare.BlockSteps
