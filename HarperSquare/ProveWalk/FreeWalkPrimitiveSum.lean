import HarperSquare.ProveWalk.DiagonalMonomialPrimitive
import HarperSquare.ProveWalk.FreeWalkExpansion

/-! Corollary B.3, first two paragraphs: sum the
displayed displaced-monomial primitives over the free walk expansion.
The closed monomials are removed with exactly their return count. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F]

lemma curl_finset_sum (U V : Derivation ℤ F F) {ι : Type*} (s : Finset ι) (A B : ι → F) :
    algebraicCurl U V (∑ i ∈ s, A i) (∑ i ∈ s, B i) =
      ∑ i ∈ s, algebraicCurl U V (A i) (B i) := by
  simp only [algebraicCurl,map_sum,Finset.sum_sub_distrib]

lemma double_sum_div_mul {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (A : ι → κ → F) (c J : F) :
    (∑ i ∈ s, ∑ j ∈ t, A i j/c*J) = (∑ i ∈ s, ∑ j ∈ t, A i j)/c*J := by
  simp only [← Finset.sum_mul,← Finset.sum_div]

def freeWalkPrimitiveComponent (D : Derivation ℤ F F) (d : ℕ) (S G : F) : F :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
    freeWalkWeight F d i j*diagonalPrimitiveComponent D S G ((i:ℤ)-j) ((d:ℤ)-i-j)

lemma freeWalkPrimitiveTerm (U V : Derivation ℤ F F)
    (hcomm : ∀ t, U (V t) = V (U t)) (d i j : ℕ) (S G : F) (hS : S ≠ 0) (hG : G ≠ 0) :
    algebraicCurl U V
      (freeWalkWeight F d i j*diagonalPrimitiveComponent U S G ((i:ℤ)-j) ((d:ℤ)-i-j))
      (freeWalkWeight F d i j*diagonalPrimitiveComponent V S G ((i:ℤ)-j) ((d:ℤ)-i-j)) =
      (freeWalkWeight F d i j*freeWalkMonomial d i j S G-
        (if 2*i = d ∧ 2*j = d then freeWalkWeight F d i j else 0))/2*algebraicLogArea U V S G := by
  classical
  have hU : U (freeWalkWeight F d i j) = 0 := by
    simp only [freeWalkWeight,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
  have hV : V (freeWalkWeight F d i j) = 0 := by
    simp only [freeWalkWeight,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
  rw [curl_const_mul U V _ _ _ hU hV,diagonal_primitive_curl U V hcomm S G hS hG]
  by_cases hc : 2*i = d ∧ 2*j = d
  · obtain ⟨hr,hs⟩ := (freeWalk_closed_iff d i j).mpr hc
    simp only [hr,hs,and_self,ite_true,freeWalkMonomial,zpow_zero,mul_one,if_pos hc]
    ring
  · have hn : ¬ ((i:ℤ)-j = 0 ∧ (d:ℤ)-i-j = 0) :=
      fun h => hc ((freeWalk_closed_iff d i j).mp h)
    simp only [if_neg hc,if_neg hn,sub_zero,freeWalkMonomial]
    ring

lemma free_walk_primitive_curl (U V : Derivation ℤ F F)
    (hcomm : ∀ t, U (V t) = V (U t)) (d : ℕ) (S G : F) (hS : S ≠ 0) (hG : G ≠ 0) :
    algebraicCurl U V (freeWalkPrimitiveComponent U d S G) (freeWalkPrimitiveComponent V d S G) =
      ((S+S⁻¹+G+G⁻¹)^d-(returnCount d:F))/2*algebraicLogArea U V S G := by
  classical
  have hDiff :
      (∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
        (freeWalkWeight F d i j*freeWalkMonomial d i j S G-
          (if 2*i = d ∧ 2*j = d then freeWalkWeight F d i j else 0))) =
        (S+S⁻¹+G+G⁻¹)^d-(returnCount d:F) := by
    simp only [Finset.sum_sub_distrib]
    rw [← free_square_power_expansion d S G hS hG,free_walk_closed_sum]
  unfold freeWalkPrimitiveComponent
  calc
    _ = ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
        (freeWalkWeight F d i j*freeWalkMonomial d i j S G-
          (if 2*i = d ∧ 2*j = d then freeWalkWeight F d i j else 0))/2*algebraicLogArea U V S G := by
      rw [curl_finset_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [curl_finset_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact freeWalkPrimitiveTerm U V hcomm d i j S G hS hG
    _ = _ := by rw [double_sum_div_mul,hDiff]

end HarperSquare.ProveWalk
