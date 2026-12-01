import HarperSquare.ProveWalk.DisplacedMonomialPrimitive

/-! Corollary B.3: substitute S=zeta1*zeta2 and
G=zeta2/zeta1 into the displayed primitives. For S^r G^s the original
exponents are n1=r-s,n2=r+s. Both simultaneous square-root choices
give this same rational one-form; their two copies are retained by
the normalization of the subsequent node sum. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [CharZero K]

lemma curl_const_mul (U V : Derivation ℤ K K) (c A B : K)
    (hU : U c = 0) (hV : V c = 0) :
    algebraicCurl U V (c*A) (c*B) = c*algebraicCurl U V A B := by
  simp only [algebraicCurl,Derivation.leibniz,hU,hV,smul_eq_mul,mul_zero,add_zero]
  ring

lemma curl_logarithmic_sum (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (S G : K) :
    algebraicCurl U V (U S/S+U G/G) (V S/S+V G/G) = 0 := by
  have hS := curl_logarithmic U V hcomm S
  have hG := curl_logarithmic U V hcomm G
  unfold algebraicCurl at hS hG ⊢
  rw [map_add,map_add]
  linear_combination hS+hG

lemma curl_logarithmic_sub (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (S G : K) :
    algebraicCurl U V (U S/S-U G/G) (V S/S-V G/G) = 0 := by
  have hS := curl_logarithmic U V hcomm S
  have hG := curl_logarithmic U V hcomm G
  unfold algebraicCurl at hS hG ⊢
  rw [map_sub,map_sub]
  linear_combination hS-hG

lemma diagonal_first_primitive (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (S G : K) (hS : S ≠ 0) (hG : G ≠ 0)
    (r s : ℤ) (hn : r-s ≠ 0) :
    algebraicCurl U V
      (((2:K)*((r-s:ℤ):K))⁻¹*((S^r*G^s)*(U S/S+U G/G)))
      (((2:K)*((r-s:ℤ):K))⁻¹*((S^r*G^s)*(V S/S+V G/G))) =
      (S^r*G^s)/2*algebraicLogArea U V S G := by
  have hnK : ((r-s:ℤ):K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hU2 : U (2:K) = 0 := by simpa using U.map_natCast 2
  have hV2 : V (2:K) = 0 := by simpa using V.map_natCast 2
  have hU : U (((2:K)*((r-s:ℤ):K))⁻¹) = 0 := by
    simp [U.leibniz_inv,U.leibniz,hU2]
  have hV : V (((2:K)*((r-s:ℤ):K))⁻¹) = 0 := by
    simp [V.leibniz_inv,V.leibniz,hV2]
  rw [curl_const_mul U V _ _ _ hU hV,curl_mul,curl_logarithmic_sum U V hcomm,
    mul_zero,add_zero,derivation_monomial U S G hS hG,derivation_monomial V S G hS hG]
  unfold algebraicLogArea
  push_cast
  push_cast at hnK
  field_simp [hnK]
  <;> ring

lemma diagonal_second_primitive (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (S G : K) (hS : S ≠ 0) (hG : G ≠ 0)
    (r s : ℤ) (hn : r+s ≠ 0) :
    algebraicCurl U V
      (-((2:K)*((r+s:ℤ):K))⁻¹*((S^r*G^s)*(U S/S-U G/G)))
      (-((2:K)*((r+s:ℤ):K))⁻¹*((S^r*G^s)*(V S/S-V G/G))) =
      (S^r*G^s)/2*algebraicLogArea U V S G := by
  have hnK : ((r+s:ℤ):K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hU2 : U (2:K) = 0 := by simpa using U.map_natCast 2
  have hV2 : V (2:K) = 0 := by simpa using V.map_natCast 2
  have hU : U (-((2:K)*((r+s:ℤ):K))⁻¹) = 0 := by
    simp [U.leibniz_inv,U.leibniz,hU2]
  have hV : V (-((2:K)*((r+s:ℤ):K))⁻¹) = 0 := by
    simp [V.leibniz_inv,V.leibniz,hV2]
  rw [curl_const_mul U V _ _ _ hU hV,curl_mul,curl_logarithmic_sub U V hcomm,
    mul_zero,add_zero,derivation_monomial U S G hS hG,derivation_monomial V S G hS hG]
  unfold algebraicLogArea
  push_cast
  push_cast at hnK
  field_simp [hnK]
  <;> ring

def diagonalPrimitiveComponent (D : Derivation ℤ K K) (S G : K) (r s : ℤ) : K :=
  if r-s = 0 then
    if r+s = 0 then 0 else -((2:K)*((r+s:ℤ):K))⁻¹*((S^r*G^s)*(D S/S-D G/G))
  else ((2:K)*((r-s:ℤ):K))⁻¹*((S^r*G^s)*(D S/S+D G/G))

lemma diagonal_primitive_curl (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (S G : K) (hS : S ≠ 0) (hG : G ≠ 0)
    (r s : ℤ) :
    algebraicCurl U V (diagonalPrimitiveComponent U S G r s)
      (diagonalPrimitiveComponent V S G r s) =
        (if r = 0 ∧ s = 0 then 0 else S^r*G^s/2*algebraicLogArea U V S G) := by
  by_cases hfirst : r-s = 0
  · by_cases hsecond : r+s = 0
    · have hr : r = 0 := by omega
      have hs : s = 0 := by omega
      simp [diagonalPrimitiveComponent,hfirst,hsecond,hr,hs,algebraicCurl]
    · have hnon : ¬ (r = 0 ∧ s = 0) := by omega
      simp only [diagonalPrimitiveComponent,if_pos hfirst,if_neg hsecond,if_neg hnon]
      exact diagonal_second_primitive U V hcomm S G hS hG r s hsecond
  · have hnon : ¬ (r = 0 ∧ s = 0) := by omega
    simp only [diagonalPrimitiveComponent,if_neg hfirst,if_neg hnon]
    exact diagonal_first_primitive U V hcomm S G hS hG r s hfirst

end HarperSquare.ProveWalk
