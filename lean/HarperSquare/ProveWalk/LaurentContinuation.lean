import HarperSquare.Core
import Mathlib.Algebra.Polynomial.Laurent

/-! The finite-root Laurent continuation used in Proposition 6.1.
Multiplication by one Laurent monomial clears all negative powers. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Polynomial Set
namespace HarperSquare.ProveWalk

/-- The same finite-root argument with coefficients themselves separated
by evaluations; iterating it handles u, z and eta in Proposition 6.1. -/
lemma laurent_zero_of_evaluation_family {R : Type*} [CommRing R] {ι : Type*}
    (χ : ι → R →+* ℂ) (hsep : ∀ r : R, (∀ i, χ i r = 0) → r = 0)
    (l : LaurentPolynomial R) (S : Set ℂˣ) (hS : S.Infinite)
    (hl : ∀ i z, z ∈ S → LaurentPolynomial.eval₂ (χ i) z l = 0) : l = 0 := by
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow l
  have hInf : ((fun z : ℂˣ => (z:ℂ)) '' S).Infinite := hS.image Units.val_injective.injOn
  have hm (i : ι) : p.map (χ i) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hInf.mono
    rintro z ⟨u,hu,rfl⟩
    change (p.map (χ i)).eval (u:ℂ) = 0
    have he := congrArg (LaurentPolynomial.eval₂ (χ i) u) hp
    rw [map_mul,hl i u hu,zero_mul,LaurentPolynomial.eval₂_toLaurent] at he
    simpa only [Polynomial.eval_map] using he
  have hpzero : p = 0 := by
    ext k
    apply hsep
    intro i
    have hc := congrArg (fun p : ℂ[X] => p.coeff k) (hm i)
    simpa using hc
  have hz : l*LaurentPolynomial.T (n:ℤ) = 0 := by rw [← hp,hpzero,map_zero]
  have hc := congrArg (fun r => r*LaurentPolynomial.T (-(n:ℤ))) hz
  simpa only [LaurentPolynomial.mul_T_assoc,add_neg_cancel,LaurentPolynomial.T_zero,
    mul_one,zero_mul] using hc

lemma laurent_zero_of_infinite_evaluations (l : LaurentPolynomial ℂ)
    (S : Set ℂˣ) (hS : S.Infinite)
    (hl : ∀ z ∈ S, LaurentPolynomial.eval₂ (RingHom.id ℂ) z l = 0) : l = 0 := by
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow l
  have hInf : ((fun z : ℂˣ => (z:ℂ)) '' S).Infinite :=
    hS.image Units.val_injective.injOn
  have hpzero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hInf.mono
    rintro z ⟨u,hu,rfl⟩
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) hp
    rw [map_mul,hl u hu,zero_mul,LaurentPolynomial.eval₂_toLaurent] at he
    simpa using he
  have hz : l*LaurentPolynomial.T (n:ℤ) = 0 := by rw [← hp,hpzero,map_zero]
  have hc := congrArg (fun r => r*LaurentPolynomial.T (-(n:ℤ))) hz
  simpa only [LaurentPolynomial.mul_T_assoc,add_neg_cancel,LaurentPolynomial.T_zero,
    mul_one,zero_mul] using hc

lemma laurent_eq_of_infinite_evaluations (l m : LaurentPolynomial ℂ)
    (S : Set ℂˣ) (hS : S.Infinite)
    (h : ∀ z ∈ S, LaurentPolynomial.eval₂ (RingHom.id ℂ) z l =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) z m) : l = m := by
  apply sub_eq_zero.mp
  apply laurent_zero_of_infinite_evaluations (l-m) S hS
  intro z hz
  simp only [map_sub,h z hz,sub_self]

end HarperSquare.ProveWalk
