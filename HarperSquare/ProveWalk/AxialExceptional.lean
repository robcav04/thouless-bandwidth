import HarperSquare.ProveWalk.LevelFibers
import HarperSquare.ProveWalk.AxialParameters
import HarperSquare.ProveWalk.TraceLaurent
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Proposition 6.5, Step 2: pull the polynomial exceptional
equation in axial coordinates back to (u,z), and clear its monomial
denominator. The resulting exceptional polynomial is still nonzero. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Polynomial Set
namespace HarperSquare.ProveWalk

abbrev AxialPullbackLaurent := LaurentPolynomial (Polynomial ℂ)

def axialPullbackPolynomial : AxialParameterRing →+* AxialPullbackLaurent :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp Polynomial.C)
    ![LaurentPolynomial.T 1*LaurentPolynomial.C X,
      LaurentPolynomial.T (-1)*LaurentPolynomial.C X]

def axialPullbackEval (u z : ℂˣ) : AxialPullbackLaurent →+* ℂ :=
  LaurentPolynomial.eval₂ (Polynomial.evalRingHom (z:ℂ)) u

lemma axialPullbackPolynomial_eval (P : AxialParameterRing) (u z : ℂˣ) :
    axialPullbackEval u z (axialPullbackPolynomial P) =
      MvPolynomial.eval ![(u:ℂ)*(z:ℂ),(z:ℂ)/(u:ℂ)] P := by
  have he : (axialPullbackEval u z).comp axialPullbackPolynomial =
      MvPolynomial.eval ![(u:ℂ)*(z:ℂ),(z:ℂ)/(u:ℂ)] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [axialPullbackEval,axialPullbackPolynomial,LaurentPolynomial.eval₂_C]
    · intro i
      fin_cases i <;> simp [axialPullbackEval,axialPullbackPolynomial,
        LaurentPolynomial.eval₂_T,LaurentPolynomial.eval₂_C,div_eq_mul_inv] <;> ring
  exact congrArg (fun h : AxialParameterRing →+* ℂ => h P) he

lemma axial_torus_surjective (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u z : ℂˣ, (u:ℂ)*(z:ℂ) = a ∧ (z:ℂ)/(u:ℂ) = b := by
  obtain ⟨u,hsq⟩ := IsAlgClosed.exists_pow_nat_eq (a/b) (by decide : 0 < 2)
  have hu : u ≠ 0 := by intro he; rw [he,zero_pow (by decide)] at hsq; exact div_ne_zero ha hb hsq.symm
  let z := a/u
  have hz : z ≠ 0 := div_ne_zero ha hu
  refine ⟨Units.mk0 u hu,Units.mk0 z hz,?_,?_⟩
  · change u*(a/u) = a
    field_simp [hu]
  · change (a/u)/u = b
    have he : u^2*b = a := (eq_div_iff hb).mp hsq
    field_simp [hu]
    linear_combination -he

lemma axialPullbackPolynomial_ne_zero (P : AxialParameterRing) (hP : P ≠ 0) :
    axialPullbackPolynomial P ≠ 0 := by
  have hp := (polynomial_pair_nonzero_locus (axialParameterDenom*P)
    (mul_ne_zero axialParameterDenom_ne_zero hP)).2.nonempty
  obtain ⟨p,hp⟩ := hp
  have he : (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ MvPolynomial.eval ![p.1,p.2] P ≠ 0 := by
    simpa only [Set.mem_setOf_eq,axialParameterDenom,map_mul,MvPolynomial.eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_ne_zero_iff] using hp
  obtain ⟨u,z,hu,hz⟩ := axial_torus_surjective p.1 p.2 he.1.1 he.1.2
  intro hzero
  have hh := congrArg (axialPullbackEval u z) hzero
  rw [axialPullbackPolynomial_eval,hu,hz,map_zero] at hh
  exact he.2 hh

end HarperSquare.ProveWalk
