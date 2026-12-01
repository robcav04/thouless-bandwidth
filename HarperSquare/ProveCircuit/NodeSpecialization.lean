import HarperSquare.ProveCircuit.NodeGeneric
import Mathlib.Order.Filter.Germ.Basic

set_option autoImplicit false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit
open RationalExpr

lemma expr_polynomial_eventually (e : RationalExpr) (P : Bivar)
    (he : e.fieldValue = bivarCast P) :
    ∀ᶠ p in rationalFilter, e.value p = bivarEval p P := by
  obtain ⟨N,D,hD,hfield,hpoint⟩ := e.fraction_certificate
  have hN : N = P*D := by
    apply IsFractionRing.injective Bivar RationalPair
    rw [map_mul]
    exact ((eq_div_iff (bivarCast_ne_zero hD)).mp (he.symm.trans hfield)).symm
  refine ⟨D,hD,?_⟩
  intro p hp
  change bivarEval p D ≠ 0 at hp
  change e.value p = bivarEval p P
  rw [hpoint p hp,hN,map_mul,mul_div_cancel_right₀ _ hp]

lemma expr_zero_eventually (e : RationalExpr) (he : e.fieldValue = 0) :
    ∀ᶠ p in rationalFilter, e.value p = 0 := by
  simpa only [map_zero] using expr_polynomial_eventually e 0 (by simpa only [map_zero] using he)

lemma expr_eq_eventually (e f : RationalExpr) (he : e.fieldValue = f.fieldValue) :
    ∀ᶠ p in rationalFilter, e.value p = f.value p := by
  have h := expr_zero_eventually (.add e (.neg f)) (by simp only [fieldValue,he,add_neg_cancel])
  filter_upwards [h] with p hp
  exact sub_eq_zero.mp hp

/-- A global representative is only used on the generic locus certified
above. Choosing the zero expression for 0 also preserves support exactly. -/
def rationalRepresentative (r : RationalPair) : RationalExpr := by
  classical
  exact if r = 0 then .const 0 else Classical.choose (rational_pair_expr r)

lemma rationalRepresentative_spec (r : RationalPair) :
    (rationalRepresentative r).fieldValue = r := by
  classical
  by_cases h : r = 0
  · subst r
    simp [rationalRepresentative,fieldValue]
  · simpa only [rationalRepresentative,if_neg h] using Classical.choose_spec (rational_pair_expr r)

abbrev rationalValue (r : RationalPair) (p : ℂ × ℂ) : ℂ :=
  (rationalRepresentative r).value p

lemma rationalValue_zero (p : ℂ × ℂ) : rationalValue 0 p = 0 := by
  classical
  simp [rationalValue,rationalRepresentative,value]

lemma rationalValue_add (a b : RationalPair) :
    ∀ᶠ p in rationalFilter, rationalValue (a+b) p = rationalValue a p+rationalValue b p :=
  expr_eq_eventually _ (.add (rationalRepresentative a) (rationalRepresentative b))
    (by simp only [fieldValue,rationalRepresentative_spec])

lemma rationalValue_mul (a b : RationalPair) :
    ∀ᶠ p in rationalFilter, rationalValue (a*b) p = rationalValue a p*rationalValue b p :=
  expr_eq_eventually _ (.mul (rationalRepresentative a) (rationalRepresentative b))
    (by simp only [fieldValue,rationalRepresentative_spec])

lemma rationalValue_inv (a : RationalPair) :
    ∀ᶠ p in rationalFilter, rationalValue a⁻¹ p = (rationalValue a p)⁻¹ :=
  expr_eq_eventually _ (.inv (rationalRepresentative a))
    (by simp only [fieldValue,rationalRepresentative_spec])

lemma rationalValue_cast (P : Bivar) :
    ∀ᶠ p in rationalFilter, rationalValue (bivarCast P) p = bivarEval p P :=
  expr_polynomial_eventually _ P (rationalRepresentative_spec _)

lemma rationalValue_one : ∀ᶠ p in rationalFilter, rationalValue 1 p = 1 := by
  simpa only [map_one] using rationalValue_cast 1

lemma rationalValue_analytic (r : RationalPair) :
    ∀ᶠ p in rationalFilter, AnalyticAt ℂ (rationalValue r) p := by
  obtain ⟨N,D,hD,hfield,hpoint⟩ := (rationalRepresentative r).fraction_certificate
  refine ⟨D,hD,?_⟩
  intro p hp
  change bivarEval p D ≠ 0 at hp
  have he : rationalValue r =ᶠ[𝓝 p] (fun s => bivarEval s N/bivarEval s D) := by
    filter_upwards [(bivar_continuous D).continuousAt.eventually_ne hp] with s hs
    exact hpoint s hs
  exact (analyticAt_congr he).mpr ((bivar_analytic N p).div (bivar_analytic D p) hp)

lemma rationalValue_ne_zero (r : RationalPair) (hr : r ≠ 0) :
    ∀ᶠ p in rationalFilter, rationalValue r p ≠ 0 := by
  obtain ⟨N,D,hD,hfield,hpoint⟩ := (rationalRepresentative r).fraction_certificate
  have hN : N ≠ 0 := by
    intro h
    have he := rationalRepresentative_spec r
    rw [hfield,h,map_zero,zero_div] at he
    exact hr he.symm
  refine ⟨N*D,mul_ne_zero hN hD,?_⟩
  intro p hp
  change bivarEval p (N*D) ≠ 0 at hp
  have hn : bivarEval p N ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).1
  have hd : bivarEval p D ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hp)).2
  change rationalValue r p ≠ 0
  rw [show rationalValue r p = bivarEval p N/bivarEval p D from hpoint p hd]
  exact div_ne_zero hn hd

/-- The rational coefficient field maps to germs on the algebraic generic
filter. This packages precisely the identities valid off finitely many
polynomial zero sets; it is not a totalised evaluation map at a point. -/
def rationalGermHom : RationalPair →+* Germ rationalFilter ℂ where
  toFun r := Germ.ofFun (rationalValue r)
  map_one' := Germ.coe_eq.mpr rationalValue_one
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall rationalValue_zero)
  map_add' a b := Germ.coe_eq.mpr (rationalValue_add a b)
  map_mul' a b := Germ.coe_eq.mpr (rationalValue_mul a b)

end HarperSquare.ProveCircuit
