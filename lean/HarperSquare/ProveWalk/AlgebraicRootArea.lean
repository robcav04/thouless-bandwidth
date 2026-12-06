import HarperSquare.ProveWalk.DisplacedMonomialPrimitive
import Mathlib.Algebra.Polynomial.Splits

/-! Proposition 6.2, Steps 1--3, in an algebraic splitting
field. These are the same logarithmic differential, root-pair exchange,
and Vieta calculations used by B.3's rational primitive. Roots in every
finite product are retained with multiplicity. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

variable {K : Type*} [Field K] [CharZero K]

lemma algebraicLogArea_self (U V : Derivation ℤ K K) (a : K) :
    algebraicLogArea U V a a = 0 := by unfold algebraicLogArea; ring

lemma algebraicLogArea_skew (U V : Derivation ℤ K K) (a b : K) :
    algebraicLogArea U V a b = -algebraicLogArea U V b a := by
  unfold algebraicLogArea
  ring

lemma algebraicLogArea_const_right (U V : Derivation ℤ K K) (a c : K)
    (hU : U c = 0) (hV : V c = 0) : algebraicLogArea U V a c = 0 := by
  simp [algebraicLogArea,hU,hV]

lemma algebraicLogArea_mul_right (U V : Derivation ℤ K K) (a b c : K)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    algebraicLogArea U V a (b*c) = algebraicLogArea U V a b+algebraicLogArea U V a c := by
  simp only [algebraicLogArea,Derivation.leibniz,smul_eq_mul]
  field_simp
  <;> ring

lemma algebraicLogArea_mul_left (U V : Derivation ℤ K K) (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    algebraicLogArea U V (a*b) c = algebraicLogArea U V a c+algebraicLogArea U V b c := by
  rw [algebraicLogArea_skew,algebraicLogArea_mul_right U V c a b ha hb]
  rw [algebraicLogArea_skew U V c a,algebraicLogArea_skew U V c b]
  ring

lemma algebraicLogArea_inv_right (U V : Derivation ℤ K K) (a b : K) (hb : b ≠ 0) :
    algebraicLogArea U V a b⁻¹ = -algebraicLogArea U V a b := by
  simp only [algebraicLogArea,Derivation.leibniz_inv,smul_eq_mul]
  field_simp
  <;> ring

lemma algebraicLogArea_zpow_right (U V : Derivation ℤ K K) (a b : K)
    (hb : b ≠ 0) (n : ℤ) :
    algebraicLogArea U V a (b^n) = (n:K)*algebraicLogArea U V a b := by
  simp only [algebraicLogArea,Derivation.leibniz_zpow,smul_eq_mul,zsmul_eq_mul]
  rw [zpow_sub₀ hb,zpow_one]
  field_simp
  <;> ring

lemma algebraicLogArea_prod_right (U V : Derivation ℤ K K) {ι : Type*}
    (s : Finset ι) (a : K) (b : ι → K) (hb : ∀ i ∈ s, b i ≠ 0) :
    algebraicLogArea U V a (∏ i ∈ s, b i) = ∑ i ∈ s, algebraicLogArea U V a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algebraicLogArea]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,algebraicLogArea_mul_right U V a (b i) _
      (hb i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun j hj => hb j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)),Finset.sum_insert hi]

lemma algebraicLogArea_prod_left (U V : Derivation ℤ K K) {ι : Type*}
    (s : Finset ι) (a : ι → K) (b : K) (ha : ∀ i ∈ s, a i ≠ 0) :
    algebraicLogArea U V (∏ i ∈ s, a i) b = ∑ i ∈ s, algebraicLogArea U V (a i) b := by
  rw [algebraicLogArea_skew,algebraicLogArea_prod_right U V s b a ha,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (algebraicLogArea_skew U V (a i) b).symm

lemma algebraic_root_pair (U V : Derivation ℤ K K) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hba : b-a ≠ 0) :
    algebraicLogArea U V a (1-a/b) = algebraicLogArea U V b (b-a) := by
  simp only [algebraicLogArea,map_sub,Derivation.map_one_eq_zero,Derivation.leibniz_div,
    smul_eq_mul]
  have hfactor : 1-a/b ≠ 0 := by rw [one_sub_div hb]; exact div_ne_zero hba hb
  field_simp
  <;> ring

lemma algebraic_root_pair_exchange (U V : Derivation ℤ K K) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (a : ι → K) (b : κ → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) (hba : ∀ i j, b j-a i ≠ 0) :
    (∑ i, algebraicLogArea U V (a i) (∏ j, (1-a i/b j))) =
      ∑ j, algebraicLogArea U V (b j) (∏ i, (b j-a i)) := by
  classical
  calc
    _ = ∑ i, ∑ j, algebraicLogArea U V (a i) (1-a i/b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply algebraicLogArea_prod_right
      intro j hj
      rw [one_sub_div (hb j)]
      exact div_ne_zero (hba i j) (hb j)
    _ = ∑ i, ∑ j, algebraicLogArea U V (b j) (b j-a i) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact algebraic_root_pair U V _ _ (ha i) (hb j) (hba i j)
    _ = ∑ j, ∑ i, algebraicLogArea U V (b j) (b j-a i) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (algebraicLogArea_prod_right U V Finset.univ (b j) (fun i => b j-a i)
        (fun i hi => hba i j)).symm

end HarperSquare.ProveWalk
