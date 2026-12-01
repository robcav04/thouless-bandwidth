import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! The square-free-factor step in Proposition 6.2. An irreducible
nonconstant factor has a nonzero Bezout certificate after denominators are
cleared. Specializing away from that certificate preserves separability. -/
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors Polynomial
open Polynomial IsLocalization
namespace HarperSquare.ProveWalk

lemma irreducible_separability_certificate {R : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [CharZero R] (P : Polynomial R) (hP : Irreducible P)
    (hdeg : P.natDegree ≠ 0) :
    ∃ A B : Polynomial R, ∃ d : R, d ≠ 0 ∧ A*P+B*P.derivative = C d := by
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hirr : Irreducible (P.map f) :=
    (hP.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map.mp hP
  obtain ⟨A,B,hAB⟩ := hirr.separable
  obtain ⟨c,hc,hAc⟩ := integerNormalization_spec R⁰ A
  obtain ⟨d,hd,hBd⟩ := integerNormalization_spec R⁰ B
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hAc hBd
  refine ⟨C d*integerNormalization R⁰ A, C c*integerNormalization R⁰ B,
    c*d, mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd), ?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [hAc,hBd,← Polynomial.derivative_map]
  simp only [map_mul, C_mul]
  linear_combination C (f c)*C (f d)*hAB

lemma separable_of_certificate {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (P A B : Polynomial R) (d : R)
    (hcert : A*P+B*P.derivative = C d) (hd : f d ≠ 0) :
    (P.map f).Separable := by
  have hm := congrArg (Polynomial.map f) hcert
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at hm
  refine ⟨C ((f d)⁻¹)*A.map f, C ((f d)⁻¹)*B.map f, ?_⟩
  calc
    _ = C ((f d)⁻¹)*(A.map f*P.map f+B.map f*(P.map f).derivative) := by ring
    _ = 1 := by rw [hm,← C_mul, inv_mul_cancel₀ hd, C_1]

end HarperSquare.ProveWalk
