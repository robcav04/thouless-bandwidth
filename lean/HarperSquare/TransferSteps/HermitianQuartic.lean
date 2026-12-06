import HarperSquare.ProveSite.CutBlocks
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Proposition 4.1 Step 2, the quartic coefficient calculation: trace zero and determinant
one remove the odd coefficients of a four-dimensional unitary. The
Hermitian square then fixes the middle coefficient. This is a general
coefficient calculation, with no specialized determinant expansion. -/
noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.TransferSteps

theorem unitary_quartic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W : Matrix ι ι ℂ) (hcard : Fintype.card ι=4) (c : ℂ)
    (hU : W.conjTranspose*W=1) (hdet : W.det=1) (htr : W.trace=0)
    (hH : (W+W.conjTranspose)*(W+W.conjTranspose)=c • 1) :
    W.charpoly = X^4+C (2-c)*X^2+1 := by
  classical
  have hU' := mul_eq_one_comm.mp hU
  have hi : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (by rw [hdet]; exact isUnit_one)
  have hinv : W⁻¹=W.conjTranspose := Matrix.inv_eq_left_inv hU
  have hrev := Matrix.charpoly_inv W hi
  norm_num [hcard,hdet] at hrev
  have h1 : W.charpoly.coeff 1=0 := by
    have hh := congrArg (fun p : ℂ[X] => p.coeff 3) hrev
    rw [hinv] at hh
    have ht : W.conjTranspose.trace=0 := by simp [Matrix.trace_conjTranspose,htr]
    have hc := Matrix.trace_eq_neg_charpoly_coeff W.conjTranspose
    norm_num only [hcard] at hc
    rw [ht] at hc
    have hh' : W.charpolyRev.coeff 3 = W.charpoly.coeff 1 := by
      rw [← Matrix.reverse_charpoly,Polynomial.coeff_reverse]
      simp [Matrix.charpoly_natDegree_eq_dim,hcard]
    rw [hh'] at hh
    have hz : W.conjTranspose.charpoly.coeff 3=0 := by linear_combination hc
    rw [hz] at hh
    exact hh.symm
  have h3 : W.charpoly.coeff 3=0 := by
    have hh := Matrix.trace_eq_neg_charpoly_coeff W
    norm_num only [hcard] at hh
    rw [htr] at hh
    linear_combination hh
  have h0 : W.charpoly.coeff 0=1 := by
    have hh := Matrix.det_eq_sign_charpoly_coeff W
    norm_num [hdet,hcard] at hh
    exact hh.symm
  have h4 : W.charpoly.coeff 4=1 := by
    simpa only [Matrix.charpoly_natDegree_eq_dim,hcard]
      using (Matrix.charpoly_monic W).coeff_natDegree
  have hshape : W.charpoly=X^4+C (W.charpoly.coeff 2)*X^2+1 := by
    ext n
    by_cases hn : n≤4
    · interval_cases n <;> simp [Polynomial.coeff_one,h0,h1,h3,h4]
    · have hh : W.charpoly.coeff n=0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa [Matrix.charpoly_natDegree_eq_dim,hcard] using (lt_of_not_ge hn))
      simp [Polynomial.coeff_one,hh,show n≠0 by omega,show n≠2 by omega,show n≠4 by omega]
  have hCH := Matrix.aeval_self_charpoly W
  rw [hshape] at hCH
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,map_one,
    Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul] at hCH
  have hh : W*W+W.conjTranspose*W.conjTranspose+(2:ℂ) • 1=c • 1 := by
    simp only [add_mul,mul_add,hU,hU'] at hH
    linear_combination (norm := module) hH
  have hinv2 : (W.conjTranspose*W.conjTranspose)*(W*W)=1 := by
    calc
      _ = W.conjTranspose*(W.conjTranspose*W)*W := by simp [mul_assoc]
      _ = 1 := by rw [hU,mul_one,hU]
  have hmul := congrArg (fun A : Matrix ι ι ℂ => A*(W*W)) hh
  simp only [add_mul,Matrix.smul_mul,Matrix.one_mul,hinv2] at hmul
  have hco : (W.charpoly.coeff 2-(2-c)) • (W*W)=0 := by
    rw [pow_succ,pow_succ,pow_succ,pow_one] at hCH
    have ht : (W*W)*(W*W)=W*W*W*W := by simp [mul_assoc]
    rw [ht] at hmul
    linear_combination (norm := module) hCH-hmul
  have hz := congrArg (fun A : Matrix ι ι ℂ =>
    (W.conjTranspose*W.conjTranspose)*A) hco
  simp only [Matrix.mul_smul,hinv2,mul_zero] at hz
  have hc := congrFun (congrFun hz (Classical.arbitrary ι)) (Classical.arbitrary ι)
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.zero_apply] at hc
  rw [sub_eq_zero.mp hc] at hshape
  exact hshape

end HarperSquare.TransferSteps
