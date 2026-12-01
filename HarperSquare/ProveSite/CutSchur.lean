import HarperSquare.ProveSite.CutTick
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-! Proposition 5.3, Step 1: the upper-triangular backward inverse
does not alter the lower corner minor of the forward Schur complement. -/
noncomputable section
open Matrix Polynomial
namespace HarperSquare.ProveSite

theorem hessenberg_lower_corner {R : Type*} [CommRing R] (n : ℕ)
    (w : ℕ → R) (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hzero : ∀ i j, j.val+1 < i.val → A i j = 0)
    (hsub : ∀ i j, i.val = j.val+1 → A i j = -w i.val) :
    A.adjugate (Fin.last n) 0 = ∏ j ∈ Finset.range n, w (j+1) := by
  let B := A.submatrix (0 : Fin (n+1)).succAbove (Fin.last n).succAbove
  have htri : B.IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    simp only [B,Matrix.submatrix_apply,Fin.succAbove_zero,Fin.succAbove_last]
    apply hzero
    change j.val+1 < i.val+1
    omega
  have hdiag (i : Fin n) : B i i = -w (i.val+1) := by
    simp only [B,Matrix.submatrix_apply,Fin.succAbove_zero,Fin.succAbove_last]
    exact hsub _ _ rfl
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero,Fin.val_last,zero_add]
  change (-1:R)^n * B.det = _
  rw [det_of_isUpperTriangular htri]
  simp_rw [hdiag]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ,Fintype.card_fin]
  rw [← mul_assoc,← pow_add,← two_mul,pow_mul]
  simp only [neg_one_sq,one_pow,one_mul]
  exact Fin.prod_univ_eq_prod_range (fun j => w (j+1)) n

theorem hessenberg_lower_corner_all {R : Type*} [CommRing R]
    (q : ℕ) (hq : 0 < q) (w : ℕ → R) (A : Matrix (Fin q) (Fin q) R)
    (hzero : ∀ i j, j.val+1 < i.val → A i j = 0)
    (hsub : ∀ i j, i.val = j.val+1 → A i j = -w i.val) :
    A.adjugate ⟨q-1,by omega⟩ ⟨0,hq⟩ = ∏ j ∈ Finset.range (q-1), w (j+1) := by
  cases q with
  | zero => omega
  | succ n =>
    simpa only [Nat.add_sub_cancel,Fin.last,Fin.zero_eta] using
      hessenberg_lower_corner n w A hzero hsub

def lowerPath (q : ℕ) (w : ℕ → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if i.val = j.val+1 then w i.val else 0

theorem lowerPath_upper_adjoint (q : ℕ) (w : ℕ → ℂ) :
    (lowerPath q w).conjTranspose.IsUpperTriangular := by
  intro i j hij
  change j.val < i.val at hij
  simp only [conjTranspose_apply,lowerPath]
  have hn : ¬ j.val = i.val+1 := by omega
  simp [hn]

theorem backward_pencil_triangular (q : ℕ) (w : ℕ → ℂ) (a z : ℂ) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose).IsUpperTriangular := by
  intro i j hij
  have hn : i ≠ j := ne_of_gt hij
  change z*(if i=j then 1 else 0)-a*(lowerPath q w).conjTranspose i j = 0
  rw [if_neg hn,lowerPath_upper_adjoint q w hij]
  ring

theorem backward_pencil_det (q : ℕ) (w : ℕ → ℂ) (a z : ℂ) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose).det = z^q := by
  rw [det_of_isUpperTriangular (backward_pencil_triangular q w a z)]
  have hd (i : Fin q) :
      (z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose) i i = z := by
    simp [lowerPath,conjTranspose_apply]
  simp_rw [hd]
  simp

theorem backward_pencil_inv_upper (q : ℕ) (w : ℕ → ℂ) (a z : ℂ) (hz : z ≠ 0) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose)⁻¹.IsUpperTriangular := by
  let D := z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose
  have hd : IsUnit D.det := by
    rw [show D.det=z^q from backward_pencil_det q w a z]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)
  letI := Matrix.invertibleOfIsUnitDet D hd
  exact Matrix.blockTriangular_inv_of_blockTriangular (backward_pencil_triangular q w a z)

def cutSchur (q : ℕ) (w : ℕ → ℂ) (a z : ℂ) (vPlus vMinus : Fin q → ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  z • 1-a • lowerPath q w + diagonal vPlus *
    (z • 1-a • (lowerPath q w).conjTranspose)⁻¹ * diagonal vMinus

theorem cutSchur_corner (q : ℕ) (hq : 0 < q) (w : ℕ → ℂ) (a z : ℂ)
    (hz : z ≠ 0) (vPlus vMinus : Fin q → ℂ) :
    (cutSchur q w a z vPlus vMinus).adjugate ⟨q-1,by omega⟩ ⟨0,hq⟩ =
      a^(q-1)*(∏ j ∈ Finset.range (q-1),w (j+1)) := by
  have hu := backward_pencil_inv_upper q w a z hz
  have he (i j : Fin q) (hij : j < i) :
      cutSchur q w a z vPlus vMinus i j =
        -(a * (if i.val=j.val+1 then w i.val else 0)) := by
    have hn : i ≠ j := ne_of_gt hij
    simp only [cutSchur,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,if_neg hn,mul_zero,zero_sub,diagonal_mul,mul_diagonal,
      hu hij,mul_zero,zero_mul,add_zero,lowerPath,smul_eq_mul,smul_zero]
  rw [hessenberg_lower_corner_all q hq (fun j => a*w j) _ ?_ ?_]
  · rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  · intro i j hij
    rw [he i j (by change j.val < i.val; omega)]
    have hn : ¬ i.val=j.val+1 := by omega
    simp [hn]
  · intro i j hij
    rw [he i j (by change j.val < i.val; omega),if_pos hij]

theorem det_sub_single_ring {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i j : ι) (c : R) :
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

theorem cutSchur_link_det (q : ℕ) (hq : 0 < q) (w : ℕ → ℂ) (a z lam : ℂ)
    (hz : z ≠ 0) (vPlus vMinus : Fin q → ℂ) :
    (cutSchur q w a z vPlus vMinus-Matrix.single (⟨0,hq⟩ : Fin q) (⟨q-1,by omega⟩ : Fin q) lam).det =
      (cutSchur q w a z vPlus vMinus).det -
        lam*(a^(q-1)*(∏ j ∈ Finset.range (q-1),w (j+1))) := by
  rw [det_sub_single_ring,cutSchur_corner q hq w a z hz vPlus vMinus]

/-- Eliminate the backward channel first; the rank-one forward link then
changes the determinant by the backward determinant times its corner minor. -/
theorem cut_block_link_det (q : ℕ) (hq : 0 < q) (w : ℕ → ℂ) (a z lam : ℂ)
    (hz : z ≠ 0) (vPlus vMinus : Fin q → ℂ) :
    let A := z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • lowerPath q w
    let D := z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose
    let B := Complex.I • diagonal vPlus
    let C := Complex.I • diagonal vMinus
    (Matrix.fromBlocks (A-Matrix.single (⟨0,hq⟩ : Fin q) (⟨q-1,by omega⟩ : Fin q) lam) B C D).det =
      (Matrix.fromBlocks A B C D).det-
        z^q*lam*(a^(q-1)*(∏ j ∈ Finset.range (q-1),w (j+1))) := by
  dsimp only
  let D := z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • (lowerPath q w).conjTranspose
  have hd : IsUnit D.det := by
    rw [show D.det=z^q from backward_pencil_det q w a z]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hz)
  letI := Matrix.invertibleOfIsUnitDet D hd
  have hschur (A : Matrix (Fin q) (Fin q) ℂ) :
      A-(Complex.I • diagonal vPlus)*⅟D*(Complex.I • diagonal vMinus) =
        A+diagonal vPlus*D⁻¹*diagonal vMinus := by
    simp only [invOf_eq_nonsing_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
  rw [Matrix.det_fromBlocks₂₂,Matrix.det_fromBlocks₂₂,hschur,hschur]
  have he : z • (1 : Matrix (Fin q) (Fin q) ℂ)-a • lowerPath q w-
      Matrix.single (⟨0,hq⟩ : Fin q) (⟨q-1,by omega⟩ : Fin q) lam+diagonal vPlus*D⁻¹*diagonal vMinus =
      cutSchur q w a z vPlus vMinus-Matrix.single (⟨0,hq⟩ : Fin q) (⟨q-1,by omega⟩ : Fin q) lam := by
    dsimp [cutSchur,D]
    abel
  rw [he,cutSchur_link_det q hq w a z lam hz vPlus vMinus]
  change D.det * ((cutSchur q w a z vPlus vMinus).det-lam*_) =
    D.det * (cutSchur q w a z vPlus vMinus).det-z^q*lam*_
  rw [show D.det=z^q from backward_pencil_det q w a z]
  ring

end HarperSquare.ProveSite





