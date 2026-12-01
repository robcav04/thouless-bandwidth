import HarperSquare.EnergyPeriodic.Periodic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Chambers' three-mode reduction for periodic transfer matrices

The transfer product of a rational-frequency almost Mathieu operator is treated as a Laurent
polynomial in a formal phase variable, one Fourier mode at a time, so that its highest and lowest
coefficients can be read off combinatorially. Rotating the phase variable by a primitive root of
unity fixes the periodic trace, which forces every Fourier coefficient outside three frequencies
`-q`, `0`, `q` to vanish; evaluating the surviving three-term identity at the actual phase variable
recovers Chambers' closed form for the periodic discriminant of the rational almost Mathieu
operator as a constant term minus a cosine of the phase.
-/

set_option autoImplicit false

noncomputable section

namespace AubryAndre.Chambers

open Matrix LaurentPolynomial

/-- The ring of formal Laurent polynomials carrying the phase Fourier modes. -/
abbrev PhasePolynomial := LaurentPolynomial ℂ

/-- Rotation of the phase variable on Laurent monomials. -/
def rotateCharacter (ω : ℂˣ) : Multiplicative ℤ →* PhasePolynomial where
  toFun n := C ((ω ^ n.toAdd : ℂˣ) : ℂ) * T n.toAdd
  map_one' := by simp
  map_mul' n m := by
    change C ((ω ^ (n.toAdd + m.toAdd) : ℂˣ) : ℂ) * T (n.toAdd + m.toAdd) = _
    rw [zpow_add, Units.val_mul, map_mul, T_add]
    ring

/-- The algebra map that substitutes `ω T` for the phase variable `T`. -/
def rotate (ω : ℂˣ) : PhasePolynomial →ₐ[ℂ] PhasePolynomial :=
  AddMonoidAlgebra.lift ℂ PhasePolynomial ℤ (rotateCharacter ω)

/-- Rotation of a single Laurent monomial by the phase character. -/
theorem rotate_monomial (ω : ℂˣ) (c : ℂ) (n : ℤ) :
    rotate ω (C c * T n) = C (c * ((ω ^ n : ℂˣ) : ℂ)) * T n := by
  rw [← single_eq_C_mul_T]
  change AddMonoidAlgebra.lift ℂ PhasePolynomial ℤ (rotateCharacter ω)
    (AddMonoidAlgebra.single n c) = _
  rw [AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def]
  change (algebraMap ℂ PhasePolynomial c) * (C ((ω ^ n : ℂˣ) : ℂ) * T n) = _
  rw [show algebraMap ℂ PhasePolynomial c = C c from rfl, map_mul, mul_assoc]

/-- Each phase rotation multiplies the `n`th Fourier coefficient by `ωⁿ`. -/
theorem rotate_coeff (ω : ℂˣ) (p : PhasePolynomial) (n : ℤ) :
    (rotate ω p).coeff n = p.coeff n * ((ω ^ n : ℂˣ) : ℂ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    rw [map_add]
    change (rotate ω p).coeff n + (rotate ω p').coeff n = (p.coeff n + p'.coeff n) * _
    rw [hp, hp', add_mul]
  | C_mul_T m c =>
    rw [rotate_monomial]
    simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst m
      rfl
    · simp

/-- A rotation-invariant Fourier coefficient vanishes unless the rotation fixes its frequency. -/
theorem coeff_eq_zero_of_rotation (ω : ℂˣ) (p : PhasePolynomial) (hrot : rotate ω p = p)
    (n : ℤ) (hn : ((ω ^ n : ℂˣ) : ℂ) ≠ 1) : p.coeff n = 0 := by
  have h := congrArg (fun f : PhasePolynomial => f.coeff n) hrot
  rw [rotate_coeff] at h
  have hz : p.coeff n * (((ω ^ n : ℂˣ) : ℂ) - 1) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)

/-- A primitive order-`q` rotation leaves only the three frequencies `-q`, `0`, and `q`. -/
theorem three_modes_of_rotation (ω : ℂˣ) (p : PhasePolynomial) (q : ℕ) (hq : 0 < q)
    (hroot : ∀ n : ℤ, ((ω ^ n : ℂˣ) : ℂ) = 1 → (q : ℤ) ∣ n)
    (hrot : rotate ω p = p)
    (hbound : ∀ n : ℤ, n < -(q : ℤ) ∨ (q : ℤ) < n → p.coeff n = 0) :
    p = C (p.coeff 0) + C (p.coeff q) * T q +
      C (p.coeff (-(q : ℤ))) * T (-(q : ℤ)) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hq0 : (q : ℤ) ≠ 0 := by omega
  apply LaurentPolynomial.ext
  intro n
  have rhs : ((C (p.coeff 0) + C (p.coeff q) * T q +
      C (p.coeff (-(q : ℤ))) * T (-(q : ℤ))) : PhasePolynomial).coeff n =
      (if n = 0 then p.coeff 0 else 0) +
      (if (q : ℤ) = n then p.coeff q else 0) +
        (if -(q : ℤ) = n then p.coeff (-(q : ℤ)) else 0) := by
    change (C (p.coeff 0)).coeff n + ((C (p.coeff q) * T q : PhasePolynomial)).coeff n +
      ((C (p.coeff (-(q : ℤ))) * T (-(q : ℤ)) : PhasePolynomial)).coeff n = _
    simp only [C_apply, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [rhs]
  by_cases hn0 : n = 0
  · subst n
    simp [hq0, Nat.ne_of_gt hq]
  by_cases hnq : n = q
  · subst n
    simp [hq0, Nat.ne_of_gt hq, show -(q : ℤ) ≠ q by omega]
  by_cases hnnq : n = -(q : ℤ)
  · subst n
    simp [hq0, Nat.ne_of_gt hq, show (q : ℤ) ≠ -(q : ℤ) by omega]
  simp only [hn0, Ne.symm hnq, Ne.symm hnnq, if_false, zero_add]
  by_cases houtside : n < -(q : ℤ) ∨ (q : ℤ) < n
  · exact hbound n houtside
  · apply coeff_eq_zero_of_rotation ω p hrot n
    intro hfix
    obtain ⟨k, hk⟩ := hroot n hfix
    have hlo : -(q : ℤ) ≤ n := by omega
    have hhi : n ≤ (q : ℤ) := by omega
    have hklo : -1 ≤ k := by nlinarith
    have hkhi : k ≤ 1 := by nlinarith
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp at hk
    · exact hnnq hk
    · exact hn0 hk
    · exact hnq hk

end AubryAndre.Chambers
