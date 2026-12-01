import HarperSquare.LayerProofs.ProductBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Proposition 8.2, Step 3: expand an ordered product around unitary
base factors and sum the norms of all nonempty perturbation words. -/
noncomputable section
open scoped Matrix.Norms.L2Operator
open Finset
namespace HarperSquare.Preprint

lemma outer_toEuclideanCLM (u v : Fin 2 → ℂ) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.vecMulVec u v) =
      InnerProductSpace.rankOne ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (star v)) := by
  -- Proposition 8.2, Step 3: the incident outer matrix is a rank-one operator.
  apply ContinuousLinearMap.ext
  intro x
  have hlin : Matrix.toEuclideanLin (Matrix.vecMulVec u v) =
      (InnerProductSpace.rankOne ℂ (WithLp.toLp 2 u)
        (WithLp.toLp 2 (star v)) : _ →ₗ[ℂ] _) := by
    apply Matrix.toEuclideanLin.symm.injective
    rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]
    ext i j
    simp [Matrix.vecMulVec_apply]
  exact congrArg (fun L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) => L x) hlin

lemma trace_mul_outer_bound (M : Mat₂ ℂ) (u v : Fin 2 → ℂ) :
    ‖(M*Matrix.vecMulVec u v).trace‖ ≤ ‖M‖*‖Matrix.vecMulVec u v‖ := by
  -- Proposition 8.2, Step 3: the rank-one contraction is bounded by
  -- the operator norm, by Cauchy–Schwarz on the two incident vectors.
  let U : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u
  let V : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (star v)
  let L := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have he : (M*Matrix.vecMulVec u v).trace = inner ℂ V (L U) := by
    rw [show L U = WithLp.toLp 2 (Matrix.mulVec M u) from Matrix.toEuclideanCLM_toLp M u]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply,
      PiLp.inner_apply, V, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  have hn : ‖Matrix.vecMulVec u v‖ = ‖U‖*‖V‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, outer_toEuclideanCLM,
      InnerProductSpace.norm_rankOne]
  rw [he, hn]
  calc
    ‖inner ℂ V (L U)‖ ≤ ‖V‖*‖L U‖ := norm_inner_le_norm _ _
    _ ≤ ‖V‖*(‖L‖*‖U‖) := mul_le_mul_of_nonneg_left (L.le_opNorm U) (norm_nonneg _)
    _ = ‖M‖*(‖U‖*‖V‖) := by dsimp [L]; rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

lemma ordered_perturbation (A B : ℕ → Mat₂ ℂ) (n : ℕ)
    (hB : ∀ j < n, ‖B j‖ ≤ 1) :
    ‖ordered A n-ordered B n‖ ≤
      (∏ j ∈ range n, (1+‖A j-B j‖))-1 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    have hprev := ih (fun j hj => hB j (by omega))
    have hA (j : ℕ) (hj : j ∈ range n) : ‖A j‖ ≤ 1+‖A j-B j‖ := by
      calc
        ‖A j‖ = ‖(A j-B j)+B j‖ := by rw [sub_add_cancel]
        _ ≤ ‖A j-B j‖+‖B j‖ := norm_add_le _ _
        _ ≤ _ := by have := hB j (by have := mem_range.mp hj; omega); linarith
    have hprod : ‖ordered A n‖ ≤ ∏ j ∈ range n, (1+‖A j-B j‖) :=
      (LayerProofs.ordered_norm_prod A n).trans
        (prod_le_prod₀ (fun j _ => norm_nonneg (A j)) hA)
    have he : A n*ordered A n-B n*ordered B n =
        (A n-B n)*ordered A n+B n*(ordered A n-ordered B n) := by
      noncomm_ring
    rw [ordered, ordered, he, prod_range_succ]
    calc
      _ ≤ ‖(A n-B n)*ordered A n‖+‖B n*(ordered A n-ordered B n)‖ := norm_add_le _ _
      _ ≤ ‖A n-B n‖*‖ordered A n‖+‖B n‖*‖ordered A n-ordered B n‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖A n-B n‖*(∏ j ∈ range n, (1+‖A j-B j‖))+
          ‖ordered A n-ordered B n‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hB n (by omega)))
      _ ≤ ‖A n-B n‖*(∏ j ∈ range n, (1+‖A j-B j‖))+
          ((∏ j ∈ range n, (1+‖A j-B j‖))-1) := add_le_add le_rfl hprev
      _ = _ := by ring

lemma ordered_perturbation_exp (A B : ℕ → Mat₂ ℂ) (n : ℕ)
    (hB : ∀ j < n, ‖B j‖ ≤ 1) :
    ‖ordered A n-ordered B n‖ ≤
      Real.exp (∑ j ∈ range n, ‖A j-B j‖)-1 := by
  apply (ordered_perturbation A B n hB).trans
  apply sub_le_sub_right
  calc
    _ ≤ ∏ j ∈ range n, Real.exp ‖A j-B j‖ := by
      apply prod_le_prod₀ (fun j _ => by positivity)
      intro j _
      simpa only [add_comm] using Real.add_one_le_exp ‖A j-B j‖
    _ = _ := (Real.exp_sum _ _).symm

lemma ordered_small_perturbation (A B : ℕ → Mat₂ ℂ) (n : ℕ)
    (hB : ∀ j < n, ‖B j‖ ≤ 1)
    (hs : (∑ j ∈ range n, ‖A j-B j‖) ≤ 1/5) :
    ‖ordered A n-ordered B n‖ < 1/4 := by
  -- Proposition 8.2, Step 3: exp(1/5)−1 < 1/4.
  have hnum : Real.exp (1/5)-1 < (1/4:ℝ) := by
    have hh := Real.abs_exp_sub_one_sub_id_le (x := (1/5:ℝ)) (by norm_num)
    have hp := (le_abs_self _).trans hh
    norm_num at hp
    linarith
  exact (ordered_perturbation_exp A B n hB).trans_lt
    ((sub_le_sub_right (Real.exp_le_exp.mpr hs) 1).trans_lt hnum)

end HarperSquare.Preprint
