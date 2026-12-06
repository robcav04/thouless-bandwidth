import HarperSquare.ProveCircuit.NodeSpecialization
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit

abbrev Point := ℂ × ℂ
abbrev pointEval (p : Point) : (Point → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : Point => ℂ) p

def polynomialLift (P : Polynomial RationalPair) : Polynomial (Point → ℂ) :=
  ⟨⟨Finsupp.mapRange rationalValue (funext rationalValue_zero) P.toFinsupp.coeff⟩⟩

lemma polynomialLift_coeff (P : Polynomial RationalPair) (n : ℕ) :
    (polynomialLift P).coeff n = rationalValue (P.coeff n) := rfl

abbrev specialize (P : Polynomial RationalPair) (p : Point) : Polynomial ℂ :=
  (polynomialLift P).map (pointEval p)

lemma specialize_coeff (P : Polynomial RationalPair) (p : Point) (n : ℕ) :
    (specialize P p).coeff n = rationalValue (P.coeff n) p := by
  rw [Polynomial.coeff_map,polynomialLift_coeff]
  rfl

lemma polynomialLift_germ (P : Polynomial RationalPair) :
    (polynomialLift P).map (Germ.coeRingHom rationalFilter) = P.map rationalGermHom := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,Polynomial.coeff_map,polynomialLift_coeff]
  rfl

/-- Finitely supported polynomial identities between generic germs hold
on one principal open dense parameter locus. -/
lemma polynomial_germ_eventually (A B : Polynomial (Point → ℂ))
    (h : A.map (Germ.coeRingHom rationalFilter) = B.map (Germ.coeRingHom rationalFilter)) :
    ∀ᶠ p in rationalFilter, A.map (pointEval p) = B.map (pointEval p) := by
  let N := max A.natDegree B.natDegree+1
  have hh (n : Fin N) : ∀ᶠ p in rationalFilter, A.coeff n p = B.coeff n p := by
    apply Germ.coe_eq.mp
    have he := congrArg (fun P : Polynomial (Germ rationalFilter ℂ) => P.coeff n.val) h
    simp only [Polynomial.coeff_map] at he
    change (Germ.ofFun (A.coeff n.val) : Germ rationalFilter ℂ) = Germ.ofFun (B.coeff n.val) at he
    exact he
  filter_upwards [eventually_all.mpr hh] with p hp
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  change A.coeff n p = B.coeff n p
  by_cases hn : n < N
  · exact hp ⟨n,hn⟩
  · have hA : A.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hn; omega)
    have hB : B.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [N] at hn; omega)
    rw [hA,hB]

lemma specialize_add (P Q : Polynomial RationalPair) :
    ∀ᶠ p in rationalFilter, specialize (P+Q) p = specialize P p+specialize Q p := by
  have h := polynomial_germ_eventually (polynomialLift (P+Q)) (polynomialLift P+polynomialLift Q) (by
    rw [Polynomial.map_add,polynomialLift_germ,polynomialLift_germ,
      polynomialLift_germ,Polynomial.map_add])
  simpa only [Polynomial.map_add] using h

lemma specialize_mul (P Q : Polynomial RationalPair) :
    ∀ᶠ p in rationalFilter, specialize (P*Q) p = specialize P p*specialize Q p := by
  have h := polynomial_germ_eventually (polynomialLift (P*Q)) (polynomialLift P*polynomialLift Q) (by
    rw [Polynomial.map_mul,polynomialLift_germ,polynomialLift_germ,
      polynomialLift_germ,Polynomial.map_mul])
  simpa only [Polynomial.map_mul] using h

lemma specialize_zero (p : Point) : specialize 0 p = 0 := by
  apply Polynomial.ext
  intro n
  simp only [specialize_coeff,Polynomial.coeff_zero,rationalValue_zero]

lemma specialize_one : ∀ᶠ p in rationalFilter, specialize 1 p = 1 := by
  have h := polynomial_germ_eventually (polynomialLift 1) 1 (by
    rw [polynomialLift_germ,Polynomial.map_one,Polynomial.map_one])
  simpa only [Polynomial.map_one] using h

lemma specialize_derivative (P : Polynomial RationalPair) :
    ∀ᶠ p in rationalFilter, specialize P.derivative p = (specialize P p).derivative := by
  have h := polynomial_germ_eventually (polynomialLift P.derivative) (polynomialLift P).derivative (by
    rw [polynomialLift_germ,← Polynomial.derivative_map,← Polynomial.derivative_map,polynomialLift_germ])
  simpa only [← Polynomial.derivative_map] using h

lemma specialize_C (r : RationalPair) (p : Point) :
    specialize (C r) p = C (rationalValue r p) := by
  apply Polynomial.ext
  intro n
  rw [specialize_coeff]
  by_cases h : n = 0
  · subst n; simp
  · simp [Polynomial.coeff_C,h,rationalValue_zero]

lemma specialize_degree (P : Polynomial RationalPair) (hP : P ≠ 0) :
    ∀ᶠ p in rationalFilter, (specialize P p).natDegree = P.natDegree ∧
      (specialize P p).leadingCoeff = rationalValue P.leadingCoeff p := by
  have hLC := rationalValue_ne_zero P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP)
  filter_upwards [hLC] with p hp
  have hn : (specialize P p).coeff P.natDegree ≠ 0 := by
    simpa only [specialize_coeff,Polynomial.coeff_natDegree] using hp
  have hupper : (specialize P p).natDegree ≤ P.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [specialize_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hn,rationalValue_zero]
  have hdeg : (specialize P p).natDegree = P.natDegree :=
    le_antisymm hupper (Polynomial.le_natDegree_of_ne_zero hn)
  refine ⟨hdeg,?_⟩
  rw [Polynomial.leadingCoeff, hdeg,specialize_coeff,Polynomial.coeff_natDegree]

/-- Separable square-free factors remain separable wherever the finite
Bezout identity for P and P' specialises, with no discriminant shortcut. -/
lemma specialize_separable (P : Polynomial RationalPair) (hP : P.Separable) :
    ∀ᶠ p in rationalFilter, (specialize P p).Separable := by
  obtain ⟨A,B,hAB⟩ := hP
  filter_upwards [specialize_add (A*P) (B*P.derivative),specialize_mul A P,
    specialize_mul B P.derivative,specialize_derivative P,specialize_one] with p hadd hmul hmul' hd hone
  have he : specialize (A*P+B*P.derivative) p = specialize 1 p := congrArg (fun Q => specialize Q p) hAB
  rw [hadd,hmul,hmul',hd,hone] at he
  exact ⟨specialize A p,specialize B p,he⟩

end HarperSquare.ProveCircuit



