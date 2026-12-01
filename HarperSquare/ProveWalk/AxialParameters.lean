import HarperSquare.ProveWalk.GenericLocus
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Algebra.CharZero.AddMonoidHom

/-! Coefficients of the cleared axial recurrence live in C[a,b,1/(a*b)].
This is the parameter ring for the square-free-factor and generic-locus
argument of Proposition 6.2. -/
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors Topology
open Filter Set
namespace HarperSquare.ProveWalk

abbrev AxialParameterRing := MvPolynomial (Fin 2) ℂ
def axialParameterDenom : AxialParameterRing := MvPolynomial.X 0*MvPolynomial.X 1
abbrev AxialParameters := Localization.Away axialParameterDenom

lemma axialParameterDenom_ne_zero : axialParameterDenom ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)

instance axialParametersIsDomain : IsDomain AxialParameters :=
  IsLocalization.Away.isDomain AxialParameters axialParameterDenom_ne_zero

lemma axialParameterMap_injective : Function.Injective (algebraMap AxialParameterRing AxialParameters) :=
  IsLocalization.injective (S := AxialParameters)
    (powers_le_nonZeroDivisors_of_noZeroDivisors axialParameterDenom_ne_zero)

instance axialParametersCharZero : CharZero AxialParameters :=
  CharZero.of_addMonoidHom (algebraMap AxialParameterRing AxialParameters).toAddMonoidHom
    (algebraMap AxialParameterRing AxialParameters).map_one axialParameterMap_injective

def axialParameterEval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : AxialParameters →+* ℂ :=
  Localization.awayLift (MvPolynomial.eval ![p.1,p.2]) axialParameterDenom
    (isUnit_iff_ne_zero.mpr (by
      simpa only [axialParameterDenom,map_mul,MvPolynomial.eval_X,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using mul_ne_zero hp.1 hp.2))

@[simp] lemma axialParameterEval_map (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (r : AxialParameterRing) :
    axialParameterEval p hp (algebraMap AxialParameterRing AxialParameters r) =
      MvPolynomial.eval ![p.1,p.2] r := by
  simp only [axialParameterEval,Localization.awayLift,IsLocalization.Away.lift_eq]

/-- A total rational representative, agreeing with the specialization map
at nonzero coordinates. The chosen denominator is a power of a*b. -/
def axialParameterValue (r : AxialParameters) (p : ℂ × ℂ) : ℂ :=
  MvPolynomial.eval ![p.1,p.2] (IsLocalization.Away.sec axialParameterDenom r).1 /
    (p.1*p.2)^(IsLocalization.Away.sec axialParameterDenom r).2

lemma axialParameterEval_eq_value (r : AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : axialParameterEval p hp r = axialParameterValue r p := by
  have hs := congrArg (axialParameterEval p hp) (IsLocalization.Away.sec_spec axialParameterDenom r)
  simp only [map_mul,axialParameterEval_map,map_pow,axialParameterDenom,
    MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hs
  exact (eq_div_iff (pow_ne_zero _ (mul_ne_zero hp.1 hp.2))).mpr hs

lemma axialParameterValue_analytic (r : AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : AnalyticAt ℂ (axialParameterValue r) p := by
  have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun s : ℂ × ℂ => ![s.1,s.2] i) p := by
    intro i
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd
  have hnum : AnalyticAt ℂ (fun s : ℂ × ℂ =>
      MvPolynomial.eval ![s.1,s.2] (IsLocalization.Away.sec axialParameterDenom r).1) p := by
    simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticAt.aeval_mvPolynomial hc (IsLocalization.Away.sec axialParameterDenom r).1
  exact hnum.div ((analyticAt_fst.mul analyticAt_snd).pow _)
    (pow_ne_zero _ (mul_ne_zero hp.1 hp.2))

lemma axialParameterNumerator_ne_zero (r : AxialParameters) (hr : r ≠ 0) :
    (IsLocalization.Away.sec axialParameterDenom r).1 ≠ 0 := by
  intro hn
  have hs := IsLocalization.Away.sec_spec axialParameterDenom r
  rw [hn,map_zero] at hs
  have hu : IsUnit (algebraMap AxialParameterRing AxialParameters
      (axialParameterDenom^(IsLocalization.Away.sec axialParameterDenom r).2)) := by
    simpa only [map_pow] using IsLocalization.Away.algebraMap_pow_isUnit
      (S := AxialParameters) axialParameterDenom (IsLocalization.Away.sec axialParameterDenom r).2
  exact hr ((mul_eq_zero.mp hs).resolve_right hu.ne_zero)

lemma axialParameter_nonzero_locus (r : AxialParameters) (hr : r ≠ 0) :
    IsOpen {p : ℂ × ℂ | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ axialParameterValue r p ≠ 0} ∧
      Dense {p : ℂ × ℂ | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ axialParameterValue r p ≠ 0} := by
  have hd := polynomial_pair_nonzero_locus
    (axialParameterDenom*(IsLocalization.Away.sec axialParameterDenom r).1)
    (mul_ne_zero axialParameterDenom_ne_zero (axialParameterNumerator_ne_zero r hr))
  have heq : {p : ℂ × ℂ | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ axialParameterValue r p ≠ 0} =
      {p : ℂ × ℂ | MvPolynomial.eval ![p.1,p.2]
        (axialParameterDenom*(IsLocalization.Away.sec axialParameterDenom r).1) ≠ 0} := by
    ext p
    simp only [mem_setOf_eq,axialParameterValue,axialParameterDenom,map_mul,
      MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨hp,hv⟩
      exact mul_ne_zero (mul_ne_zero hp.1 hp.2) (div_ne_zero_iff.mp hv).1
    · intro h
      obtain ⟨hab,hn⟩ := mul_ne_zero_iff.mp h
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
      exact ⟨⟨ha,hb⟩,div_ne_zero hn (pow_ne_zero _ hab)⟩
  rw [heq]
  exact hd

end HarperSquare.ProveWalk
