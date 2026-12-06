import HarperSquare.PreprintAxial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Analytic.Polynomial

set_option autoImplicit false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit

/-! Proposition 6.2, generic square-free factorisation: rational functions
of (u,z) can be specialised off a proper algebraic exceptional set. -/
abbrev Bivar := Polynomial (Polynomial ℂ)
abbrev RationalPair := FractionRing Bivar
abbrev bivarEval (p : ℂ × ℂ) : Bivar →+* ℂ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom p.1) p.2
abbrev bivarCast : Bivar →+* RationalPair := algebraMap Bivar RationalPair

lemma bivarCast_ne_zero {P : Bivar} (h : P ≠ 0) : bivarCast P ≠ 0 := by
  intro hz
  apply h
  apply IsFractionRing.injective Bivar RationalPair
  simpa only [map_zero] using hz

inductive RationalExpr where
  | const : ℂ → RationalExpr
  | first : RationalExpr
  | second : RationalExpr
  | add : RationalExpr → RationalExpr → RationalExpr
  | mul : RationalExpr → RationalExpr → RationalExpr
  | neg : RationalExpr → RationalExpr
  | inv : RationalExpr → RationalExpr

namespace RationalExpr

def fieldValue : RationalExpr → RationalPair
  | .const c => bivarCast (C (C c))
  | .first => bivarCast (C X)
  | .second => bivarCast X
  | .add a b => a.fieldValue+b.fieldValue
  | .mul a b => a.fieldValue*b.fieldValue
  | .neg a => -a.fieldValue
  | .inv a => a.fieldValue⁻¹

def value : RationalExpr → (ℂ × ℂ) → ℂ
  | .const c, _ => c
  | .first, p => p.1
  | .second, p => p.2
  | .add a b, p => a.value p+b.value p
  | .mul a b, p => a.value p*b.value p
  | .neg a, p => -a.value p
  | .inv a, p => (a.value p)⁻¹

/-- One denominator controls all subexpressions, including inverse-zero
subexpressions. Thus equalities in the rational function field specialise
on a genuine algebraic open set, not via a totalised evaluation homomorphism. -/
lemma fraction_certificate (e : RationalExpr) :
    ∃ N D : Bivar, D ≠ 0 ∧ e.fieldValue = bivarCast N/bivarCast D ∧
      ∀ p, bivarEval p D ≠ 0 → e.value p = bivarEval p N/bivarEval p D := by
  induction e with
  | const c =>
    refine ⟨C (C c),1,one_ne_zero,?_,?_⟩
    · simp [fieldValue]
    · intro p _; simp [value,bivarEval]
  | first =>
    refine ⟨C X,1,one_ne_zero,?_,?_⟩
    · simp [fieldValue]
    · intro p _; simp [value,bivarEval]
  | second =>
    refine ⟨X,1,one_ne_zero,?_,?_⟩
    · simp [fieldValue]
    · intro p _; simp [value,bivarEval]
  | add e f ihe ihf =>
    obtain ⟨N,D,hD,he,hep⟩ := ihe
    obtain ⟨M,E,hE,hf,hfp⟩ := ihf
    refine ⟨N*E+M*D,D*E,mul_ne_zero hD hE,?_,?_⟩
    · simp only [fieldValue,he,hf,map_add,map_mul]
      field_simp [bivarCast_ne_zero hD,bivarCast_ne_zero hE] <;> ring
    · intro p hp
      have hd : bivarEval p D ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).1
      have he' : bivarEval p E ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).2
      simp only [value,hep p hd,hfp p he',map_add,map_mul]
      field_simp [hd,he'] <;> ring
  | mul e f ihe ihf =>
    obtain ⟨N,D,hD,he,hep⟩ := ihe
    obtain ⟨M,E,hE,hf,hfp⟩ := ihf
    refine ⟨N*M,D*E,mul_ne_zero hD hE,?_,?_⟩
    · simp only [fieldValue,he,hf,map_mul]
      ring
    · intro p hp
      have hd : bivarEval p D ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).1
      have he' : bivarEval p E ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).2
      simp only [value,hep p hd,hfp p he',map_mul]
      ring
  | neg e ih =>
    obtain ⟨N,D,hD,he,hep⟩ := ih
    refine ⟨-N,D,hD,?_,?_⟩
    · simp only [fieldValue,he,map_neg] <;> ring
    · intro p hp; simp only [value,hep p hp,map_neg] <;> ring
  | inv e ih =>
    obtain ⟨N,D,hD,he,hep⟩ := ih
    by_cases hN : N = 0
    · refine ⟨0,D,hD,?_,?_⟩
      · simp only [fieldValue,he,hN,map_zero,zero_div,inv_zero]
      · intro p hp; simp only [value,hep p hp,hN,map_zero,zero_div,inv_zero]
    · refine ⟨D*D,N*D,mul_ne_zero hN hD,?_,?_⟩
      · simp only [fieldValue,he,map_mul]
        field_simp [bivarCast_ne_zero hN,bivarCast_ne_zero hD] <;> ring
      · intro p hp
        have hn : bivarEval p N ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).1
        have hd : bivarEval p D ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).2
        simp only [value,hep p hd,map_mul]
        field_simp [hn,hd] <;> ring

def power (e : RationalExpr) : ℕ → RationalExpr
  | 0 => .const 1
  | n+1 => .mul e (power e n)

lemma fieldValue_power (e : RationalExpr) (n : ℕ) :
    (power e n).fieldValue = e.fieldValue^n := by
  induction n with
  | zero => simp [power,fieldValue]
  | succ n ih => simp [power,fieldValue,ih,pow_succ,mul_comm]

end RationalExpr
end HarperSquare.ProveCircuit
