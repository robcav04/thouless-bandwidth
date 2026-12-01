import HarperSquare.StopProofs.TickAlgebra

noncomputable section
open Matrix
namespace HarperSquare.StopProofs

def inclusion (f : Flux) (s : ℂ) : Matrix (Bool × Fin f.q) (Fin f.q) ℂ :=
  fun i j => if i.2=j then (if i.1 then s else 1)/(Real.sqrt 2:ℂ) else 0

lemma sqrt_two_sq : (Real.sqrt 2:ℂ)^2=2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma sqrt_two_ne : (Real.sqrt 2:ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))

lemma inclusion_isometry (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1) :
    (inclusion f s).conjTranspose * inclusion f s = 1 := by
  rcases hs with rfl | rfl <;> ext i j
  all_goals
    by_cases hij : i=j
    · subst j
      simp [inclusion, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, apply_ite (starRingEnd ℂ)]
      field_simp [sqrt_two_ne]
      linear_combination -sqrt_two_sq
    · have hji := Ne.symm hij
      simp [inclusion, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, apply_ite (starRingEnd ℂ), hij, hji]

lemma site_inclusion_eigen (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1) :
    swap f 1 * inclusion f s = s • inclusion f s := by
  rcases hs with rfl | rfl <;> ext ⟨i,a⟩ j <;> cases i
  all_goals
    by_cases h : a=j
    · subst j
      simp [swap, inclusion, mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        apply_ite (starRingEnd ℂ)]
      <;> ring
    · simp [swap, inclusion, mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        apply_ite (starRingEnd ℂ), h, Ne.symm h]

lemma pair_compression (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1) (A : Block f) :
    (inclusion f s).conjTranspose * (swap f A * swap f 1) * inclusion f s =
      (1/2:ℂ) • (A+A.conjTranspose) := by
  rcases hs with rfl | rfl <;> ext i j <;>
    simp [inclusion, swap, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      Matrix.one_apply, apply_ite (starRingEnd ℂ)] <;>
    field_simp <;> linear_combination -(A i j + (starRingEnd ℂ) (A j i))*sqrt_two_sq

lemma inclusion_orthogonal (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1) :
    (inclusion f s).conjTranspose*inclusion f (-s)=0 := by
  rcases hs with rfl | rfl <;> ext i j
  all_goals
    by_cases hij : i=j
    · subst j
      simp [inclusion, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        apply_ite (starRingEnd ℂ)]
      <;> ring
    · have hji := Ne.symm hij
      simp [inclusion, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        apply_ite (starRingEnd ℂ), hij, hji]

end HarperSquare.StopProofs
