import HarperSquare.EnergyAlgebra
import Mathlib.LinearAlgebra.Matrix.Block
noncomputable section
open Matrix Polynomial
namespace HarperSquare
def weightedPath (q : ℕ) (w : ℕ → ℝ) : Matrix (Fin q) (Fin q) ℝ := fun i j =>
  if j.val = i.val+1 then w j.val else if i.val = j.val+1 then w i.val else 0

theorem path_pencil_cofactor (n : ℕ) (w : ℕ → ℝ) (E : ℝ) :
    (E • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - weightedPath (n+1) w).adjugate
      0 (Fin.last n) = ∏ j ∈ Finset.range n, w (j+1) := by
  let A := E • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) - weightedPath (n+1) w
  let B := A.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove
  have htri : B.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have h0 : ¬ i.val = j.val+1 := by omega
    have h1 : ¬ j.val+1 = i.val+1 := by omega
    have h2 : ¬ i.val = j.val+1+1 := by omega
    simp only [B, A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, weightedPath,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h0, h1, h2, ite_false, mul_zero, sub_zero]
  have hdiag (i : Fin n) : B i i = -w (i.val+1) := by
    have h0 : ¬ i.val = i.val+1 := by omega
    simp only [B, A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, weightedPath,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h0, ite_false, ite_true, mul_zero, zero_sub]
  change A.adjugate 0 (Fin.last n) = _
  rw [adjugate_fin_succ_eq_det_submatrix]
  change (-1:ℝ)^n * B.det = _
  rw [det_of_isLowerTriangular B htri]
  simp_rw [hdiag]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  exact Fin.prod_univ_eq_prod_range (fun j => w (j+1)) n

theorem det_sub_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) (c : ℝ) :
    (A-Matrix.single i j c).det = A.det-c*A.adjugate j i := by
  have heq : A-Matrix.single i j c = A.updateRow i (A i + (-c) • Pi.single j 1) := by
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simp [Matrix.single, Matrix.updateRow_apply, sub_eq_add_neg]
      · simp [Matrix.single, hb, Ne.symm hb, Matrix.updateRow_apply]
    · simp [Matrix.single, ha, Ne.symm ha, Matrix.updateRow_apply]
  rw [heq, det_updateRow_add, Matrix.updateRow_eq_self, det_updateRow_smul,
    ← adjugate_apply]
  ring

theorem path_pencil_cofactor_all (q : ℕ) (hq : 0 < q) (w : ℕ → ℝ) (E : ℝ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℝ) - weightedPath q w).adjugate
      ⟨0, hq⟩ ⟨q-1, by omega⟩ = ∏ j ∈ Finset.range (q-1), w (j+1) := by
  cases q with
  | zero => omega
  | succ n => simpa only [Nat.add_sub_cancel, Fin.last, Fin.zero_eta] using path_pencil_cofactor n w E
end HarperSquare

