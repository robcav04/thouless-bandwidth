import HarperSquare.ProveWalk.AxialExceptional

/-! Proposition 6.5, Step 2: clearing the pulled-back Laurent
exceptional equation gives a nonzero ordinary bivariate polynomial, to
which the finite-level elimination argument applies. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Polynomial
namespace HarperSquare.ProveWalk

lemma levelPolynomialEval_swap (u z : ℂ) (P : LevelPolynomialRing) :
    levelPolynomialEval u z (Polynomial.Bivariate.swap P) = levelPolynomialEval z u P := by
  change ((Polynomial.Bivariate.swap P).map (Polynomial.evalRingHom u)).eval z =
    (P.map (Polynomial.evalRingHom z)).eval u
  rw [Polynomial.map_evalRingHom_eval,Polynomial.map_evalRingHom_eval]
  simpa only [Polynomial.coe_aevalAeval_eq_evalEval] using
    (Polynomial.Bivariate.aevalAeval_swap u z P)

lemma axial_exceptional_clearing (P : AxialParameterRing) (hP : P ≠ 0) :
    ∃ N : ℕ, ∃ R : LevelPolynomialRing, R ≠ 0 ∧ ∀ u z : ℂˣ,
      levelPolynomialEval u z R = (u:ℂ)^N*
        MvPolynomial.eval ![(u:ℂ)*(z:ℂ),(z:ℂ)/(u:ℂ)] P := by
  let l := axialPullbackPolynomial P
  have hl : l ≠ 0 := axialPullbackPolynomial_ne_zero P hP
  obtain ⟨N,Q,hQ⟩ := LaurentPolynomial.exists_T_pow l
  have hQne : Q ≠ 0 := by
    intro hzero
    have hz : l*LaurentPolynomial.T (N:ℤ) = 0 := by rw [← hQ,hzero,map_zero]
    have hh := congrArg (fun a => a*LaurentPolynomial.T (-(N:ℤ))) hz
    apply hl
    simpa only [LaurentPolynomial.mul_T_assoc,add_neg_cancel,LaurentPolynomial.T_zero,
      mul_one,zero_mul] using hh
  refine ⟨N,Polynomial.Bivariate.swap Q,?_,?_⟩
  · intro hzero
    apply hQne
    exact Polynomial.Bivariate.swap.injective (hzero.trans (map_zero _).symm)
  · intro u z
    have hleft : axialPullbackEval u z Q.toLaurent = levelPolynomialEval z u Q := by
      dsimp only [axialPullbackEval,levelPolynomialEval]
      rw [LaurentPolynomial.eval₂_toLaurent]
      simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,
        Polynomial.eval_map]
    have he := congrArg (axialPullbackEval u z) hQ
    rw [hleft,map_mul] at he
    have hlval : axialPullbackEval u z l =
        MvPolynomial.eval ![(u:ℂ)*(z:ℂ),(z:ℂ)/(u:ℂ)] P := axialPullbackPolynomial_eval P u z
    have ht : axialPullbackEval u z (LaurentPolynomial.T (N:ℤ)) = (u:ℂ)^N := by
      simp [axialPullbackEval,LaurentPolynomial.eval₂_T]
    rw [hlval,ht] at he
    rw [levelPolynomialEval_swap,he,mul_comm]

end HarperSquare.ProveWalk
