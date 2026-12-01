import HarperSquare.Core
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The two-eigenvalue interpolation used in Remark 6.3. -/
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
namespace HarperSquare.ProveWalk

/-- The polynomial divided difference of a power, in trace and determinant. -/
def powerFactor (t d : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => t*powerFactor t d (n+1)-d*powerFactor t d n

/-- The off-diagonal entry satisfies the characteristic quadratic recurrence. -/
lemma offDiagonal_recurrence (A : Mat₂ ℂ) (n : ℕ) :
    (A^(n+2)) 0 1 = A.trace*(A^(n+1)) 0 1 - A.det*(A^n) 0 1 := by
  simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

lemma offDiagonal_factor (A : Mat₂ ℂ) (n : ℕ) :
    (A^n) 0 1 = A 0 1*powerFactor A.trace A.det n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [powerFactor]
  | one => simp [powerFactor]
  | more n ih₀ ih₁ =>
    rw [offDiagonal_recurrence, powerFactor, ih₀, ih₁]
    ring

/-- The divided difference is polynomial in both matrix invariants,
so it stays analytic even at the straight node, where the off-diagonal vanishes. -/
lemma powerFactor_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t d : E → ℂ) (p : E) (ht : AnalyticAt ℂ t p) (hd : AnalyticAt ℂ d p)
    (n : ℕ) : AnalyticAt ℂ (fun a => powerFactor (t a) (d a) n) p := by
  induction n using Nat.twoStepInduction with
  | zero => exact analyticAt_const
  | one => exact analyticAt_const
  | more n ih₀ ih₁ => exact (ht.mul ih₁).sub (hd.mul ih₀)

lemma powerFactor_roots (l₁ l₂ : ℂ) (hne : l₁ ≠ l₂) (n : ℕ) :
    powerFactor (l₁+l₂) (l₁*l₂) n = (l₁^n-l₂^n)/(l₁-l₂) := by
  have h : ∀ k, powerFactor (l₁+l₂) (l₁*l₂) k*(l₁-l₂) = l₁^k-l₂^k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [powerFactor]
    | one => simp [powerFactor]
    | more k ih₀ ih₁ =>
      rw [powerFactor]
      simp only [pow_succ] at ih₁ ⊢
      linear_combination (l₁+l₂)*ih₁-l₁*l₂*ih₀
  exact (eq_div_iff (sub_ne_zero.mpr hne)).mpr (h n)

/-- Remark 6.3: polynomial interpolation at the two distinct transfer roots.
The scalar recurrence is precisely reduction modulo their characteristic quadratic. -/
lemma offDiagonal_interpolation (A : Mat₂ ℂ) (l₁ l₂ : ℂ)
    (h₁ : A.charpoly.eval l₁ = 0) (h₂ : A.charpoly.eval l₂ = 0)
    (hne : l₁ ≠ l₂) (n : ℕ) :
    (A^n) 0 1 = A 0 1*(l₁^n-l₂^n)/(l₁-l₂) := by
  have h₁' : l₁^2-A.trace*l₁+A.det = 0 := by
    simpa [Matrix.charpoly_fin_two] using h₁
  have h₂' : l₂^2-A.trace*l₂+A.det = 0 := by
    simpa [Matrix.charpoly_fin_two] using h₂
  have hsum : A.trace = l₁+l₂ := by
    have h : (l₁-l₂)*(A.trace-l₁-l₂) = 0 := by
      linear_combination h₂'-h₁'
    have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hz
  have hprod : A.det = l₁*l₂ := by
    rw [hsum] at h₁'
    linear_combination h₁'
  have hpow : ∀ k : ℕ, (A^k) 0 1*(l₁-l₂) = A 0 1*(l₁^k-l₂^k) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih₀ ih₁ =>
      rw [offDiagonal_recurrence, hsum, hprod]
      simp only [pow_succ] at ih₁ ⊢
      linear_combination (l₁+l₂)*ih₁-l₁*l₂*ih₀
  exact (eq_div_iff (sub_ne_zero.mpr hne)).mpr (hpow n)

end HarperSquare.ProveWalk
