import HarperSquare.ProveWalk.AlgebraicVietaSteps
import HarperSquare.ProveWalk.RootSumSymmetry

/-! Proposition 6.2, Steps 1--3 in the splitting field
used by Corollary B.3. Each root is indexed as an element of the
root multiset, so all original multiplicities are retained. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def polynomialRootArea (U V : Derivation ℤ F F) (P Q : F[X]) : F :=
  algebraicRootSum P (fun η => algebraicLogArea U V η (Q.eval η))

lemma polynomial_root_value (P : F[X]) (hP : P ≠ 0) (η : P.roots.ToType) : P.eval (η:F) = 0 :=
  (Polynomial.mem_roots hP).mp Multiset.coe_mem

lemma polynomial_root_nonzero (P : F[X]) (hP0 : P.eval 0 ≠ 0) (η : P.roots.ToType) : (η:F) ≠ 0 := by
  have hP : P ≠ 0 := by intro he; rw [he,eval_zero] at hP0; exact hP0 rfl
  intro he
  apply hP0
  simpa only [he] using polynomial_root_value P hP η

lemma polynomial_root_factor (P : F[X]) (hP : P.Splits) :
    P = C P.leadingCoeff*∏ η : P.roots.ToType, (X-C (η:F)) := by
  nth_rw 1 [hP.eq_prod_roots]
  congr 1
  have he := Multiset.map_univ P.roots (fun η : F => (X-C η : F[X]))
  exact congrArg Multiset.prod he.symm

lemma polynomial_root_area_exchange (U V : Derivation ℤ F F) (P Q : F[X])
    (hP : P.Splits) (hQ : Q.Splits) (hP0 : P.eval 0 ≠ 0) (hQ0 : Q.eval 0 ≠ 0)
    (hUL : U P.leadingCoeff = 0) (hVL : V P.leadingCoeff = 0)
    (hUZ : U (Q.eval 0) = 0) (hVZ : V (Q.eval 0) = 0)
    (hno : ∀ η : P.roots.ToType, Q.eval (η:F) ≠ 0) :
    polynomialRootArea U V P Q = polynomialRootArea U V Q P := by
  have hPn : P ≠ 0 := by intro he; exact hP0 (by rw [he,eval_zero])
  have hQn : Q ≠ 0 := by intro he; exact hQ0 (by rw [he,eval_zero])
  unfold polynomialRootArea
  rw [algebraicRootSum_eq_fintype,algebraicRootSum_eq_fintype]
  apply algebraic_factored_area_exchange U V P Q
    (fun η : P.roots.ToType => (η:F)) (fun η : Q.roots.ToType => (η:F)) P.leadingCoeff (Q.eval 0)
    (leadingCoeff_ne_zero.mpr hPn) hQ0 hUL hVL hUZ hVZ
    (polynomial_root_nonzero P hP0) (polynomial_root_nonzero Q hQ0) _
    (polynomial_root_factor P hP) (polynomial_root_factor Q hQ) rfl
  intro η ζ he
  apply hno η
  have hz : (ζ:F) = (η:F) := sub_eq_zero.mp he
  rw [← hz]
  exact polynomial_root_value Q hQn ζ

lemma polynomial_area_first_halfstep (U V : Derivation ℤ F F) (P Q Qnew : F[X])
    (a b cz : F) (hP : P.Splits) (ha : a ≠ 0) (hb : b ≠ 0) (hcz : cz ≠ 0)
    (hUL : U P.leadingCoeff = 0) (hVL : V P.leadingCoeff = 0)
    (hUZ : U cz = 0) (hVZ : V cz = 0) (hP0 : P.eval 0 = a*cz)
    (hno : ∀ η : P.roots.ToType, Q.eval (η:F) ≠ 0)
    (hnew : ∀ η : P.roots.ToType, Qnew.eval (η:F) = b*(η:F)*Q.eval (η:F)) :
    polynomialRootArea U V P Qnew-polynomialRootArea U V P Q = algebraicLogArea U V a b := by
  have hPzero : P.eval 0 ≠ 0 := by rw [hP0]; exact mul_ne_zero ha hcz
  have hPn : P ≠ 0 := by intro he; exact hPzero (by rw [he,eval_zero])
  unfold polynomialRootArea
  rw [algebraicRootSum_eq_fintype,algebraicRootSum_eq_fintype,← Finset.sum_sub_distrib]
  calc
    _ = ∑ η : P.roots.ToType, algebraicLogArea U V (η:F) b := by
      apply Finset.sum_congr rfl
      intro η hη
      rw [hnew η]
      exact algebraic_first_halfstep U V (η:F) b (Q.eval (η:F))
        (polynomial_root_nonzero P hPzero η) hb (hno η)
    _ = _ := algebraic_vieta_backward U V P P.leadingCoeff a b cz
      (fun η : P.roots.ToType => (η:F)) (leadingCoeff_ne_zero.mpr hPn) ha hcz hUL hVL hUZ hVZ
      (polynomial_root_nonzero P hPzero) (polynomial_root_factor P hP) hP0

lemma polynomial_area_second_halfstep (U V : Derivation ℤ F F) (Q P Pnew : F[X])
    (b : F) (hQ : Q.Splits) (hb : b ≠ 0) (hQ0 : Q.eval 0 ≠ 0)
    (hUL : U Q.leadingCoeff = 0) (hVL : V Q.leadingCoeff = 0)
    (hUZ : U (Q.eval 0) = 0) (hVZ : V (Q.eval 0) = 0)
    (hno : ∀ η : Q.roots.ToType, P.eval (η:F) ≠ 0)
    (hnew : ∀ η : Q.roots.ToType, Pnew.eval (η:F) = (η:F)/b*P.eval (η:F)) :
    polynomialRootArea U V Q Pnew-polynomialRootArea U V Q P = 0 := by
  have hQn : Q ≠ 0 := by intro he; exact hQ0 (by rw [he,eval_zero])
  unfold polynomialRootArea
  rw [algebraicRootSum_eq_fintype,algebraicRootSum_eq_fintype,← Finset.sum_sub_distrib]
  calc
    _ = ∑ η : Q.roots.ToType, -algebraicLogArea U V (η:F) b := by
      apply Finset.sum_congr rfl
      intro η hη
      rw [hnew η]
      exact algebraic_second_halfstep U V (η:F) b (P.eval (η:F))
        (polynomial_root_nonzero Q hQ0 η) hb (hno η)
    _ = 0 := by
      rw [Finset.sum_neg_distrib,algebraic_vieta_forward U V Q Q.leadingCoeff b
        (fun η : Q.roots.ToType => (η:F)) (leadingCoeff_ne_zero.mpr hQn)
        hUL hVL hUZ hVZ (polynomial_root_nonzero Q hQ0) (polynomial_root_factor Q hQ),neg_zero]

end HarperSquare.ProveWalk
