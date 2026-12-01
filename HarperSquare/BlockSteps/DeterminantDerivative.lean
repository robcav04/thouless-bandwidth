import HarperSquare.EnergyAlgebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-! Proposition 2.1, final paragraph: Jacobi's formula, written as the
derivative of the Leibniz expansion. At a repeated Hermitian eigenvalue
all one-row minors vanish, so the determinant's phase derivative is zero. -/
noncomputable section
open scoped Topology
open Matrix Polynomial Finset
namespace HarperSquare.BlockSteps

theorem det_hasDerivAt {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun y => A y i j) (B i j) x) :
    HasDerivAt (fun y => (A y).det)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑ i : Fin n, (∏ j ∈ univ.erase i, A x (σ j) j) * B (σ i) i) x := by
  simp only [Matrix.det_apply']
  exact HasDerivAt.fun_sum (fun σ _ => by
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
        h (σ j) j)).const_mul (Equiv.Perm.sign σ : ℂ))

/-- In a diagonal eigenbasis, vanishing of every erased product is
precisely vanishing of all cofactors, including the off-diagonal ones. -/
theorem det_hasDerivAt_zero_of_diagonal {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (x : ℝ) (d : Fin n → ℂ)
    (hd : A x = diagonal d)
    (hz : ∀ i, (∏ j ∈ univ.erase i, d j) = 0)
    (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    HasDerivAt (fun y => (A y).det) 0 x := by
  have hp (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      (∏ j ∈ univ.erase i, A x (σ j) j) = 0 := by
    rw [hd]
    by_cases he : ∀ j ∈ univ.erase i, σ j = j
    · simpa only [diagonal_apply_eq] using
        (show (∏ j ∈ univ.erase i, diagonal d (σ j) j) = 0 by
          calc
            _ = ∏ j ∈ univ.erase i, d j := prod_congr rfl (by
              intro j hj; rw [he j hj, diagonal_apply_eq])
            _ = 0 := hz i)
    · push_neg at he
      obtain ⟨j,hj,hne⟩ := he
      exact prod_eq_zero hj (diagonal_apply_ne _ hne)
  have hh := det_hasDerivAt A (fun i j => deriv (fun y => A y i j) x) x
    (fun i j => (h i j).hasDerivAt)
  simpa only [hp, zero_mul, sum_const_zero, mul_zero] using hh

/-- A double zero of a product of linear factors kills each cofactor.
Fix one zero factor; all other erased products already contain it, and
the derivative is the sole remaining erased product. -/
theorem erased_products_of_double_root {n : ℕ} (v : Fin n → ℂ) (E : ℂ)
    (hroot : (∏ i, (E-v i)) = 0)
    (hderiv : (∑ i, ∏ j ∈ univ.erase i, (E-v j)) = 0) :
    ∀ i, (∏ j ∈ univ.erase i, (E-v j)) = 0 := by
  obtain ⟨k,_,hk⟩ := prod_eq_zero_iff.mp hroot
  have hother (i : Fin n) (hi : i ≠ k) :
      (∏ j ∈ univ.erase i, (E-v j)) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hi.symm,mem_univ _⟩) hk
  have hk' : (∏ j ∈ univ.erase k, (E-v j)) = 0 := by
    rwa [sum_eq_single k (fun i _ hi => hother i hi) (by simp)] at hderiv
  intro i
  by_cases hi : i = k
  · simpa only [hi] using hk'
  · exact hother i hi

end HarperSquare.BlockSteps
