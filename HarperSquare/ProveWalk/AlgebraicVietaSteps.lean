import HarperSquare.ProveWalk.AlgebraicFactoredArea

/-! Proposition 6.2, Steps 1 and 3, used in B.3:
replace the sum of root logarithmic differentials by the root product,
then apply the two triangular half-steps and restore the east wrap. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [CharZero K]

lemma algebraicLogArea_const_left (U V : Derivation ℤ K K) (a b : K)
    (hU : U a = 0) (hV : V a = 0) : algebraicLogArea U V a b = 0 := by
  simp [algebraicLogArea,hU,hV]

lemma algebraic_vieta_differential (U V : Derivation ℤ K K) {ι : Type*} [Fintype ι]
    (P : K[X]) (c b : K) (a : ι → K) (hc : c ≠ 0)
    (hU : U c = 0) (hV : V c = 0) (ha : ∀ i, a i ≠ 0)
    (hP : P = C c*∏ i, (X-C (a i))) :
    (∑ i, algebraicLogArea U V (a i) b) = algebraicLogArea U V (P.eval 0) b := by
  classical
  have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => ha i)
  have hsign : (-1:K)^Fintype.card ι ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hUs : U ((-1:K)^Fintype.card ι) = 0 := by simp [U.leibniz_pow]
  have hVs : V ((-1:K)^Fintype.card ι) = 0 := by simp [V.leibniz_pow]
  rw [algebraic_factored_eval_zero P c a hP]
  rw [algebraicLogArea_mul_left U V c _ b hc (mul_ne_zero hsign hprod),
    algebraicLogArea_const_left U V c b hU hV,zero_add,
    algebraicLogArea_mul_left U V _ _ b hsign hprod,
    algebraicLogArea_const_left U V _ b hUs hVs,zero_add,
    algebraicLogArea_prod_left U V Finset.univ a b (fun i hi => ha i)]

lemma algebraic_vieta_backward (U V : Derivation ℤ K K) {ι : Type*} [Fintype ι]
    (P : K[X]) (c a b cz : K) (η : ι → K) (hc : c ≠ 0) (ha : a ≠ 0) (hcz : cz ≠ 0)
    (hUc : U c = 0) (hVc : V c = 0) (hUz : U cz = 0) (hVz : V cz = 0)
    (hη : ∀ i, η i ≠ 0) (hP : P = C c*∏ i, (X-C (η i))) (hZero : P.eval 0 = a*cz) :
    (∑ i, algebraicLogArea U V (η i) b) = algebraicLogArea U V a b := by
  rw [algebraic_vieta_differential U V P c b η hc hUc hVc hη hP,hZero,
    algebraicLogArea_mul_left U V a cz b ha hcz,
    algebraicLogArea_const_left U V cz b hUz hVz,add_zero]

lemma algebraic_vieta_forward (U V : Derivation ℤ K K) {ι : Type*} [Fintype ι]
    (P : K[X]) (c b : K) (η : ι → K) (hc : c ≠ 0)
    (hUc : U c = 0) (hVc : V c = 0) (hU0 : U (P.eval 0) = 0) (hV0 : V (P.eval 0) = 0)
    (hη : ∀ i, η i ≠ 0) (hP : P = C c*∏ i, (X-C (η i))) :
    (∑ i, algebraicLogArea U V (η i) b) = 0 := by
  rw [algebraic_vieta_differential U V P c b η hc hUc hVc hη hP]
  exact algebraicLogArea_const_left U V _ b hU0 hV0

lemma algebraic_first_halfstep (U V : Derivation ℤ K K) (η b Q : K)
    (hη : η ≠ 0) (hb : b ≠ 0) (hQ : Q ≠ 0) :
    algebraicLogArea U V η (b*η*Q)-algebraicLogArea U V η Q = algebraicLogArea U V η b := by
  rw [algebraicLogArea_mul_right U V η (b*η) Q (mul_ne_zero hb hη) hQ,
    algebraicLogArea_mul_right U V η b η hb hη,algebraicLogArea_self]
  ring

lemma algebraic_second_halfstep (U V : Derivation ℤ K K) (η b P : K)
    (hη : η ≠ 0) (hb : b ≠ 0) (hP : P ≠ 0) :
    algebraicLogArea U V η (η/b*P)-algebraicLogArea U V η P = -algebraicLogArea U V η b := by
  rw [div_eq_mul_inv,algebraicLogArea_mul_right U V η (η*b⁻¹) P
    (mul_ne_zero hη (inv_ne_zero hb)) hP,
    algebraicLogArea_mul_right U V η η b⁻¹ hη (inv_ne_zero hb),
    algebraicLogArea_self,algebraicLogArea_inv_right U V η b hb]
  ring

lemma algebraic_restore_wrap (U V : Derivation ℤ K K) (η b Q : K) (n : ℤ)
    (hη : η ≠ 0) (hb : b ≠ 0) (hQ : Q ≠ 0) :
    algebraicLogArea U V η (b*η^n*Q)-algebraicLogArea U V η Q = algebraicLogArea U V η b := by
  rw [algebraicLogArea_mul_right U V η (b*η^n) Q (mul_ne_zero hb (zpow_ne_zero _ hη)) hQ,
    algebraicLogArea_mul_right U V η b (η^n) hb (zpow_ne_zero _ hη),
    algebraicLogArea_zpow_right U V η η hη n,algebraicLogArea_self,mul_zero]
  ring

end HarperSquare.ProveWalk
