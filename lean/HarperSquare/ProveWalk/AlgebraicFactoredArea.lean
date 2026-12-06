import HarperSquare.ProveWalk.AlgebraicRootArea

/-! Proposition 6.2, Steps 1--2: Vieta and the root-pair
exchange in the finite splitting field used for B.3's primitive.
The forward polynomial is normalized by its fixed constant term;
the backward polynomial by its fixed leading coefficient. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [CharZero K]

lemma algebraicLogArea_const_mul_right (U V : Derivation ℤ K K) (a b c : K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hU : U c = 0) (hV : V c = 0) :
    algebraicLogArea U V a (c*b) = algebraicLogArea U V a b := by
  rw [algebraicLogArea_mul_right U V a c b hc hb,
    algebraicLogArea_const_right U V a c hU hV,zero_add]

lemma algebraic_factored_eval_zero {ι : Type*} [Fintype ι] (P : K[X]) (c : K)
    (a : ι → K) (hP : P = C c*∏ i, (X-C (a i))) :
    P.eval 0 = c*((-1:K)^Fintype.card ι*∏ i, a i) := by
  classical
  rw [hP]
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,zero_sub,
    Finset.prod_neg,Finset.card_univ]

lemma algebraic_normalized_factored_eval {ι : Type*} [Fintype ι] (P : K[X]) (c : K)
    (a : ι → K) (hP : P = C c*∏ i, (X-C (a i))) (ha : ∀ i, a i ≠ 0) (t : K) :
    P.eval t = P.eval 0*∏ i, (1-t/a i) := by
  classical
  have hden : (∏ i, -a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i hi => neg_ne_zero.mpr (ha i))
  have hprod : (∏ i, (1-t/a i)) = (∏ i, (t-a i))/(∏ i, -a i) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    field_simp [ha i]
    <;> ring
  simp only [hP,eval_mul,eval_C,eval_prod,eval_sub,eval_X,zero_sub]
  rw [hprod]
  field_simp [hden]

lemma algebraic_vieta_area (U V : Derivation ℤ K K) {ι : Type*} [Fintype ι]
    (a : ι → K) (s b c : K) (ha : ∀ i, a i ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0)
    (hU : U c = 0) (hV : V c = 0) (hprod : (∏ i, a i) = c*s) :
    (∑ i, algebraicLogArea U V (a i) b) = algebraicLogArea U V s b := by
  classical
  rw [← algebraicLogArea_prod_left U V Finset.univ a b (fun i hi => ha i),hprod]
  rw [algebraicLogArea_skew,algebraicLogArea_const_mul_right U V b s c hs hc hU hV,
    algebraicLogArea_skew U V b s,neg_neg]

lemma algebraic_factored_area_exchange (U V : Derivation ℤ K K) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (P Q : K[X]) (a : ι → K) (b : κ → K)
    (cLead cZero : K) (hLead : cLead ≠ 0) (hZero : cZero ≠ 0)
    (hUL : U cLead = 0) (hVL : V cLead = 0) (hUZ : U cZero = 0) (hVZ : V cZero = 0)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) (hba : ∀ i j, b j-a i ≠ 0)
    (hP : P = C cLead*∏ i, (X-C (a i)))
    (hQ : Q = C Q.leadingCoeff*∏ j, (X-C (b j))) (hQ0 : Q.eval 0 = cZero) :
    (∑ i, algebraicLogArea U V (a i) (Q.eval (a i))) =
      ∑ j, algebraicLogArea U V (b j) (P.eval (b j)) := by
  classical
  have hQeval (i : ι) : Q.eval (a i) = cZero*∏ j, (1-a i/b j) := by
    rw [algebraic_normalized_factored_eval Q Q.leadingCoeff b hQ hb,hQ0]
  have hPeval (j : κ) : P.eval (b j) = cLead*∏ i, (b j-a i) := by
    rw [hP]
    simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  simp_rw [hQeval,hPeval]
  have hprodQ (i : ι) : (∏ j, (1-a i/b j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [one_sub_div (hb j)]
    exact div_ne_zero (hba i j) (hb j)
  simp_rw [algebraicLogArea_const_mul_right U V _ _ cZero (hprodQ _) hZero hUZ hVZ,
    algebraicLogArea_const_mul_right U V _ _ cLead
      (Finset.prod_ne_zero_iff.mpr (fun i hi => hba i _)) hLead hUL hVL]
  exact algebraic_root_pair_exchange U V a b ha hb hba

end HarperSquare.ProveWalk
