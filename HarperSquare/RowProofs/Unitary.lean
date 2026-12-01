import HarperSquare.RowProofs.Algebra
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
open Matrix
namespace HarperSquare.RowProofs

theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with h
    · subst i
      simp
    · symm
      apply Nat.mod_eq_of_lt
      have hi := i.isLt
      have hine : i.val ≠ n := by
        intro he
        apply h
        exact Fin.ext he
      omega

def weightedPermutation {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (w : ι → ℂ) :
    Matrix ι ι ℂ := fun i j => if i = σ j then w j else 0

theorem weightedPermutation_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    (weightedPermutation σ w).conjTranspose * weightedPermutation σ w = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst j
      simp [weightedPermutation, Matrix.conjTranspose_apply, Matrix.one_apply,
        star_eq_inv_of_norm_one _ (hw i)]
      have hn : w i ≠ 0 := by intro h; simpa [h] using hw i
      simp [hn]
    · simp [weightedPermutation, Matrix.conjTranspose_apply, hij, Matrix.one_apply]
  · intro b _ hb
    simp [weightedPermutation, Matrix.conjTranspose_apply, hb]
  · simp

theorem cutEast_unitary (f : Flux) : (cutEast f).conjTranspose*cutEast f = 1 := by
  have he : cutEast f = weightedPermutation (finRotate f.q) (fun _ => 1) := by
    ext i j
    have hr := rotate_val j
    simp [cutEast, weightedPermutation, ← hr, Fin.ext_iff]
  rw [he]
  exact weightedPermutation_unitary _ _ (by simp)

theorem cutNorth_unitary (f : Flux) : (cutNorth f).conjTranspose*cutNorth f = 1 := by
  have he : cutNorth f = weightedPermutation (finRotate f.q)
      (fun j => -omega f^(-((j.val:ℤ)+1))) := by
    ext i j
    have hr := rotate_val j
    simp [cutNorth, weightedPermutation, ← hr, Fin.ext_iff]
  rw [he]
  apply weightedPermutation_unitary
  intro i
  simp [norm_zpow, omega_norm_one]

theorem swap_hermitian (f : Flux) (A : Block f) : (swap f A).conjTranspose = swap f A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k <;> simp [swap, Matrix.conjTranspose_apply]

theorem swap_square (f : Flux) (A : Block f) (hA : A.conjTranspose*A = 1) :
    swap f A*swap f A = 1 := by
  have hA' : A*A.conjTranspose = 1 := mul_eq_one_comm.mp hA
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      swap, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply,
      Prod.mk.injEq, and_false, and_true, false_and, true_and]
  · simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hA' j) l
  · simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hA j) l

theorem pulse_unitary (f : Flux) (A : Block f) (hA : A.conjTranspose*A = 1) (k : ℝ) :
    (pulse f A k).conjTranspose*pulse f A k = 1 := by
  have hs := swap_square f A hA
  have hh := swap_hermitian f A
  have hc : ((Real.cos (k/2):ℂ)^2 + (Real.sin (k/2):ℂ)^2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k/2)
  have he : (pulse f A k).conjTranspose*pulse f A k =
      ((Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2) •
        (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) := by
    simp only [pulse, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hh, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hs]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
  rw [he, hc, one_smul]

theorem product_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.conjTranspose*A = 1) (hB : B.conjTranspose*B = 1) :
    (A*B).conjTranspose*(A*B) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = B.conjTranspose*(A.conjTranspose*A)*B := by simp only [mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB]

theorem reflecting_unitary (f : Flux) (k : ℝ) :
    (reflectingTick f k).conjTranspose*reflectingTick f k = 1 := by
  apply product_unitary
  · exact product_unitary _ _ (pulse_unitary f _ (cutEast_unitary f) k)
      (pulse_unitary f _ (cutNorth_unitary f) k)
  · simp only [Matrix.conjTranspose_smul, swap_hermitian, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, swap_square f 1 (by simp)]
    simp [Complex.I_sq]

end HarperSquare.RowProofs
