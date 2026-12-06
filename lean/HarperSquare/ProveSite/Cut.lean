import HarperSquare.Core
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Lemma 5.2: the cancelled first factor is a rank-one outer product.
Taking the trace of the remaining product gives (5.2), including q=1. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

theorem cancelled_row (f : Flux) (u z : ℂ) (hz : z ≠ 0) :
    Frow f u z (-1) 0 = (r u/z) • Matrix.vecMulVec ![1,z] ![1,z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frow, rowOver, r, Matrix.vecMulVec, div_eq_mul_inv]
  all_goals field_simp <;> ring

theorem ordered_first (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    ordered A (n+1) = ordered (fun j => A (j+1)) n * A 0 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    change A (n+1)*ordered A (n+1) =
      (A (n+1)*ordered (fun j => A (j+1)) n)*A 0
    rw [ih, mul_assoc]

theorem cancelled_trace (f : Flux) (u z : ℂ) (hz : z ≠ 0) :
    D f u z = (r u/z)*dotProduct ![1,z]
      ((ordered (fun j => Frow f u z (-1) (j+1)) (f.q-1)).mulVec ![1,z]) := by
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  unfold D transfer
  rw [← hq, ordered_first, cancelled_row f u z hz, Matrix.mul_smul, Matrix.trace_smul]
  congr 1
  simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec,
    Fin.sum_univ_two]
  ring

theorem outer_product_rank (z : ℂ) : (Matrix.vecMulVec ![1,z] ![1,z]).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  let B := Matrix.vecMulVec ![(1:ℂ),z] ![(1:ℂ),z]
  have hd : (B.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)).det ≠ 0 := by
    simp [B, Matrix.det_fin_one, Matrix.vecMulVec]
  have h := Matrix.rank_submatrix_le B (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  rw [Matrix.rank_of_det_ne_zero hd] at h
  change 1 ≤ B.rank
  simpa only [Fintype.card_fin] using h

theorem cut_factorization (f : Flux) (u z : ℂ) (hz : z ≠ 0) :
    Frow f u z (-1) 0 = (r u/z) • Matrix.vecMulVec ![1,z] ![1,z] ∧
    D f u z = (r u/z)*dotProduct ![1,z]
      ((ordered (fun j => Frow f u z (-1) (j+1)) (f.q-1)).mulVec ![1,z]) ∧
    (r u ≠ 0 → (Frow f u z (-1) 0).rank = 1) ∧
    D f Complex.I z = 0 ∧ D f (-Complex.I) z = 0 := by
  refine ⟨cancelled_row f u z hz, cancelled_trace f u z hz, ?_, ?_, ?_⟩
  · intro hr
    rw [cancelled_row f u z hz,
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (div_ne_zero hr hz)), outer_product_rank]
  · rw [cancelled_trace f Complex.I z hz]
    simp [r, Complex.inv_I]
  · rw [cancelled_trace f (-Complex.I) z hz]
    simp [r, Complex.inv_I]

end HarperSquare.ProveSite
