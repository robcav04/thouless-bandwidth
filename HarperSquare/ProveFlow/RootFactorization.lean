import HarperSquare.ProveFlow.FiniteFibers
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators

/-! The monic stopped-root factorization used to extend the stopped velocity
in Proposition 7.2, Step 1. -/
noncomputable section
open Polynomial Finset
namespace HarperSquare.ProveFlow

/-- Differentiating at one of the listed roots leaves precisely all the
other root differences, as used in the stopped time form. -/
theorem derivative_at_listed_root {I : Type*} [Fintype I] [DecidableEq I]
    (p : Polynomial ℂ) (c : ℂ) (z : I → ℂ)
    (hp : p = C c*∏ i, (X-C (z i))) (i : I) :
    p.derivative.eval (z i) = c*∏ j ∈ univ.erase i, (z i-z j) := by
  rw [hp,← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp [Polynomial.derivative_mul,Polynomial.eval_mul,Polynomial.eval_prod]

end HarperSquare.ProveFlow
