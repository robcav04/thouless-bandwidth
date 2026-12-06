import HarperSquare.EnergyPeriodic.Fibre
import HarperSquare.EnergyPeriodic.Transfer
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The fibre characteristic polynomial and the periodic discriminant

Identifies the characteristic polynomial of a finite Bloch fibre matrix with the periodic trace
polynomial minus the phase level `z + z⁻¹`, first at a nonreal unit seam (where the fibre matrix
is Hermitian and its eigenvalues are simple), then everywhere on the circle by continuity in the
phase `φ` from a dense set of angles with `sin φ ≠ 0`. Specializing to `φ = 0` and `φ = π`
recovers the periodic and antiperiodic discriminant identities used elsewhere.
-/

set_option autoImplicit false

noncomputable section

namespace AubryAndre.Fibre

open Matrix Polynomial

/-- Two monic degree-`q` polynomials with `q` common distinct roots coincide. -/
theorem monic_eq_of_common_roots (q : ℕ) (P Q : Polynomial ℂ) (hP : P.Monic) (hQ : Q.Monic)
    (hdegP : P.natDegree = q) (hdegQ : Q.natDegree = q)
    (f : Fin q → ℂ) (hf : Function.Injective f)
    (hPf : ∀ i, P.eval (f i) = 0) (hQf : ∀ i, Q.eval (f i) = 0) : P = Q := by
  apply sub_eq_zero.mp
  by_cases hzero : P - Q = 0
  · exact hzero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hf
  · intro i
    simp [hPf i, hQf i]
  · rw [Fintype.card_fin, Polynomial.natDegree_lt_iff_degree_lt hzero]
    have hdeg : P.degree = Q.degree := by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, Polynomial.degree_eq_natDegree hQ.ne_zero,
        hdegP, hdegQ]
    have h := Polynomial.degree_sub_lt hdeg hP.ne_zero (hP.leadingCoeff.trans hQ.leadingCoeff.symm)
    rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hdegP] at h

end AubryAndre.Fibre
