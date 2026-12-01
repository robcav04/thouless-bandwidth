import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Corollary B.3, first proof paragraph: the two displayed
primitives of a displaced free-square monomial. The calculation is
algebraic, so it applies on each algebraic node branch as well as in
the rational free-wrap coordinates. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

variable {K : Type*} [Field K] [CharZero K]

def algebraicLogArea (U V : Derivation ℤ K K) (a b : K) : K :=
  U a/a*(V b/b)-V a/a*(U b/b)

def algebraicCurl (U V : Derivation ℤ K K) (A B : K) : K := U B-V A

lemma curl_logarithmic (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (b : K) :
    algebraicCurl U V (U b/b) (V b/b) = 0 := by
  unfold algebraicCurl
  rw [U.leibniz_div,V.leibniz_div,hcomm]
  simp only [smul_eq_mul]
  ring

lemma curl_mul (U V : Derivation ℤ K K) (m A B : K) :
    algebraicCurl U V (m*A) (m*B) =
      U m*B-V m*A+m*algebraicCurl U V A B := by
  simp only [algebraicCurl,Derivation.leibniz,smul_eq_mul]
  ring

lemma derivation_monomial (U : Derivation ℤ K K) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (n₁ n₂ : ℤ) :
    U (a^n₁*b^n₂) = a^n₁*b^n₂*((n₁:K)*(U a/a)+(n₂:K)*(U b/b)) := by
  rw [U.leibniz,U.leibniz_zpow,U.leibniz_zpow]
  simp only [smul_eq_mul,zsmul_eq_mul]
  rw [zpow_sub₀ ha,zpow_sub₀ hb,zpow_one,zpow_one]
  field_simp
  <;> ring

lemma displaced_monomial_first_primitive (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (n₁ n₂ : ℤ) (hn : n₁ ≠ 0) :
    algebraicCurl U V ((n₁:K)⁻¹*(a^n₁*b^n₂)*(U b/b))
      ((n₁:K)⁻¹*(a^n₁*b^n₂)*(V b/b)) =
        a^n₁*b^n₂*algebraicLogArea U V a b := by
  have hnK : (n₁:K) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hU : U ((n₁:K)⁻¹) = 0 := by simp [U.leibniz_inv]
  have hV : V ((n₁:K)⁻¹) = 0 := by simp [V.leibniz_inv]
  rw [curl_mul,curl_logarithmic U V hcomm,mul_zero,add_zero]
  rw [U.leibniz,V.leibniz,hU,hV]
  simp only [smul_eq_mul,zero_mul,add_zero]
  rw [derivation_monomial U a b ha hb,derivation_monomial V a b ha hb]
  unfold algebraicLogArea
  field_simp
  <;> ring

lemma displaced_monomial_second_primitive (U V : Derivation ℤ K K)
    (hcomm : ∀ t, U (V t) = V (U t)) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (n₂ : ℤ) (hn : n₂ ≠ 0) :
    algebraicCurl U V (-(n₂:K)⁻¹*b^n₂*(U a/a))
      (-(n₂:K)⁻¹*b^n₂*(V a/a)) = b^n₂*algebraicLogArea U V a b := by
  have he := displaced_monomial_first_primitive U V hcomm b a hb ha n₂ 0 hn
  simp only [zpow_zero,mul_one] at he
  unfold algebraicCurl at he ⊢
  simp only [neg_mul,map_neg,neg_sub_neg]
  rw [← neg_sub,he]
  unfold algebraicLogArea
  ring

end HarperSquare.ProveWalk
