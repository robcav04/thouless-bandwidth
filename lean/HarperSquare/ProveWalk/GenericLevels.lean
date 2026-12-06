import HarperSquare.ProveWalk.GenericSeparable
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! Proposition 6.5, Step 2: each irreducible exceptional
component belongs to at most one level of a coprime polynomial pencil.
Over the fraction field this leaves only finitely many bad levels. -/
set_option autoImplicit false
noncomputable section
open scoped Polynomial nonZeroDivisors
open Polynomial IsLocalization
namespace HarperSquare.ProveWalk

lemma distinct_polynomial_levels_coprime {F K : Type*} [Field F] [Field K]
    (κ : F →+* K) (P Q : Polynomial K) (hPQ : IsCoprime P Q)
    (x y : F) (hxy : x ≠ y) : IsCoprime (P-C (κ x)*Q) (P-C (κ y)*Q) := by
  obtain ⟨A,B,hAB⟩ := hPQ
  let d : K := κ y-κ x
  have hd : d ≠ 0 := by
    intro he
    exact hxy (κ.injective (sub_eq_zero.mp he).symm)
  refine ⟨C d⁻¹*(A*C (κ y)+B),C d⁻¹*(-A*C (κ x)-B),?_⟩
  calc
    _ = C d⁻¹*(C d*(A*P+B*Q)) := by dsimp [d]; rw [map_sub]; ring
    _ = 1 := by rw [hAB,mul_one,← C_mul,inv_mul_cancel₀ hd,C_1]

lemma irreducible_generic_level {F K : Type*} [Field F] [Field K]
    (κ : F →+* K) (P Q : Polynomial K) (hPQ : IsCoprime P Q)
    (I : Polynomial K) (hI : Irreducible I) :
    ∃ S : Finset F, ∀ x ∉ S, IsCoprime I (P-C (κ x)*Q) := by
  classical
  by_cases hbad : ∃ x : F, I ∣ P-C (κ x)*Q
  · obtain ⟨x₀,hx₀⟩ := hbad
    refine ⟨{x₀},?_⟩
    intro x hx
    apply hI.coprime_iff_not_dvd.mpr
    intro hIx
    have hne : x₀ ≠ x := by intro he; exact hx (by simp [he])
    obtain ⟨A,B,hAB⟩ := distinct_polynomial_levels_coprime κ P Q hPQ x₀ x hne
    apply hI.not_isUnit
    apply isUnit_of_dvd_one
    rw [← hAB]
    exact dvd_add (dvd_mul_of_dvd_right hx₀ A) (dvd_mul_of_dvd_right hIx B)
  · refine ⟨∅,?_⟩
    intro x hx
    exact hI.coprime_iff_not_dvd.mpr (fun h => hbad ⟨x,h⟩)

lemma polynomial_generic_levels {F K : Type*} [Field F] [Field K]
    (κ : F →+* K) (P Q : Polynomial K) (hPQ : IsCoprime P Q)
    (R : Polynomial K) (hR : R ≠ 0) :
    ∃ S : Finset F, ∀ x ∉ S, IsCoprime R (P-C (κ x)*Q) := by
  classical
  revert hR
  refine WfDvdMonoid.induction_on_irreducible R ?_ ?_ ?_
  · intro h
    exact False.elim (h rfl)
  · intro R hUnit hR
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hUnit
    refine ⟨∅,?_⟩
    intro x hx
    exact ⟨a,0,by simpa only [zero_mul,add_zero] using ha⟩
  · intro R I hR0 hI ih hIR
    obtain ⟨SI,hSI⟩ := irreducible_generic_level κ P Q hPQ I hI
    obtain ⟨SR,hSR⟩ := ih hR0
    refine ⟨SI∪SR,?_⟩
    intro x hx
    have hn : x ∉ SI ∧ x ∉ SR := by simpa only [Finset.mem_union,not_or] using hx
    exact (hSI x hn.1).mul_left (hSR x hn.2)

/-- Polynomial elimination after denominators in the coefficient
fraction field are cleared, as used for the finite exceptional fibres. -/
lemma coprime_fraction_certificate {R : Type*} [CommRing R] [IsDomain R]
    (P Q : Polynomial R)
    (hPQ : IsCoprime (P.map (algebraMap R (FractionRing R)))
      (Q.map (algebraMap R (FractionRing R)))) :
    ∃ A B : Polynomial R, ∃ d : R, d ≠ 0 ∧ A*P+B*Q = C d := by
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  obtain ⟨A,B,hAB⟩ := hPQ
  obtain ⟨c,hc,hAc⟩ := integerNormalization_spec R⁰ A
  obtain ⟨d,hd,hBd⟩ := integerNormalization_spec R⁰ B
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hAc hBd
  refine ⟨C d*integerNormalization R⁰ A,C c*integerNormalization R⁰ B,
    c*d,mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd),?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective R K)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
  rw [hAc,hBd]
  simp only [map_mul]
  linear_combination C (f c)*C (f d)*hAB

/-- A denominator-cleared Bezout identity bounds the common zeros by
finitely many first coordinates, each with finitely many second coordinates.
This is the polynomial-elimination step in Proposition 6.5, Step 2. -/
lemma finite_common_zeros_of_certificate
    (P Q A B : Polynomial (Polynomial ℂ)) (d : Polynomial ℂ) (hd : d ≠ 0)
    (hcert : A*P+B*Q = C d) :
    Set.Finite {p : ℂ × ℂ |
      (P.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      (Q.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      Q.map (Polynomial.evalRingHom p.1) ≠ 0} := by
  let S : Set (ℂ × ℂ) := {p |
      (P.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      (Q.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      Q.map (Polynomial.evalRingHom p.1) ≠ 0}
  have hfirst : (Prod.fst '' S).Finite := by
    apply (Polynomial.finite_setOfPred_isRoot hd).subset
    rintro u ⟨p,hp,rfl⟩
    have he := congrArg (fun L : Polynomial (Polynomial ℂ) =>
      (L.map (Polynomial.evalRingHom p.1)).eval p.2) hcert
    change d.eval p.1 = 0
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp.1,hp.2.1,
      mul_zero,zero_add,Polynomial.coe_evalRingHom] using he.symm
  apply Set.Finite.of_finite_fibers Prod.fst hfirst
  intro u hu
  obtain ⟨p,hp,hpu⟩ := hu
  have hQ : Q.map (Polynomial.evalRingHom u) ≠ 0 := by simpa only [← hpu] using hp.2.2
  apply ((Polynomial.finite_setOfPred_isRoot hQ).image (fun z => (u,z))).subset
  intro p hp
  have he : p.1 = u := hp.2
  refine ⟨p.2,?_,?_⟩
  · change (Q.map (Polynomial.evalRingHom u)).eval p.2 = 0
    simpa only [← he] using hp.1.2.1
  · exact Prod.ext he.symm rfl

end HarperSquare.ProveWalk
