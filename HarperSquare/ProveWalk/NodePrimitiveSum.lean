import HarperSquare.ProveWalk.FreeWalkPrimitiveSum
import HarperSquare.ProveWalk.FieldAxialArea

/-! Corollary B.3: sum the displaced-walk primitives
over all actual backward nodes. The simultaneous square-root choices
give identical rational coefficients; their two copies cancel the
factor two in the printed normalization 2*q^2. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

lemma algebraicLogArea_pow_left (U V : Derivation ℤ F F) (a b : F) (ha : a ≠ 0) (n : ℕ) :
    algebraicLogArea U V (a^n) b = (n:F)*algebraicLogArea U V a b := by
  have he := algebraicLogArea_zpow_right U V b a ha (n:ℤ)
  simp only [zpow_natCast,Int.cast_natCast] at he
  calc
    _ = -algebraicLogArea U V b (a^n) := algebraicLogArea_skew U V _ _
    _ = -((n:F)*algebraicLogArea U V b a) := by rw [he]
    _ = _ := by rw [algebraicLogArea_skew U V b a]; ring

lemma curl_root_sum (U V : Derivation ℤ F F) (P : F[X]) (A B : F → F) :
    algebraicCurl U V (algebraicRootSum P A) (algebraicRootSum P B) =
      algebraicRootSum P (fun η => algebraicCurl U V (A η) (B η)) := by
  simp only [algebraicCurl,algebraicRootSum_eq_fintype,map_sum,Finset.sum_sub_distrib]

lemma root_sum_const_mul (P : F[X]) (c : F) (A : F → F) :
    algebraicRootSum P (fun η => c*A η) = c*algebraicRootSum P A := by
  rw [algebraicRootSum_eq_fintype,algebraicRootSum_eq_fintype,Finset.mul_sum]

variable [Algebra ℂ F]

def nodePrimitiveComponent (D : Derivation ℤ F F) (f : Flux) (d : ℕ) (u z : F) : F :=
  ((f.q:F)^2)⁻¹*algebraicRootSum (fieldNodePolynomial f u z)
    (fun η => freeWalkPrimitiveComponent D d (η^f.q) (fieldNodeGain f u z η))

lemma node_primitive_curl (U V : Derivation ℤ F F)
    (hcomm : ∀ t, U (V t) = V (U t)) (f : Flux) (d : ℕ) (u z : F) (hu : u ≠ 0) (hz : z ≠ 0)
    (hU : ∀ c : ℂ, U (algebraMap ℂ F c) = 0) (hV : ∀ c : ℂ, V (algebraMap ℂ F c) = 0)
    (hJ : algebraicLogArea U V (u*z) (z/u) = 2)
    (hsplit : ∀ m : ℕ, 1 ≤ m → m ≤ f.q →
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) m).1.Splits ∧
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) m).2.Splits) :
    algebraicCurl U V (nodePrimitiveComponent U f d u z) (nodePrimitiveComponent V f d u z) =
      (fieldD f u z)^d-(returnCount d:F) := by
  let P := fieldNodePolynomial f u z
  have hp : ∀ j, j < f.q → omega f^j ≠ 0 := fun j hj => pow_ne_zero _ (Complex.exp_ne_zero _)
  have hnorm := field_pair_normalization (fun j => omega f^j) f.q f.q_pos hp (by simp)
    (u*z) (z/u) (mul_ne_zero hu hz) (div_ne_zero hz hu) U V hU hV
  have hP0 : P.eval 0 ≠ 0 := hnorm.p_zero_ne (mul_ne_zero hu hz)
  have hPn : P ≠ 0 := by intro he; exact hP0 (by rw [he,eval_zero])
  have hEach (η : P.roots.ToType) :
      algebraicCurl U V
        (freeWalkPrimitiveComponent U d ((η:F)^f.q) (fieldNodeGain f u z (η:F)))
        (freeWalkPrimitiveComponent V d ((η:F)^f.q) (fieldNodeGain f u z (η:F))) =
      (((fieldD f u z)^d-(returnCount d:F))/2*(f.q:F))*
        algebraicLogArea U V (η:F) (fieldNodeGain f u z (η:F)) := by
    have hη := polynomial_root_nonzero P hP0 η
    have hroot := polynomial_root_value P hPn η
    obtain ⟨hG,hD⟩ := field_node_free_wraps f u z (η:F) hu hz hη hroot
    have he := free_walk_primitive_curl U V hcomm d ((η:F)^f.q) (fieldNodeGain f u z (η:F))
      (pow_ne_zero _ hη) hG
    rw [← hD,algebraicLogArea_pow_left U V (η:F) (fieldNodeGain f u z (η:F)) hη f.q] at he
    simpa only [mul_assoc] using he
  have hRoot :
      algebraicRootSum P (fun η => algebraicCurl U V
        (freeWalkPrimitiveComponent U d (η^f.q) (fieldNodeGain f u z η))
        (freeWalkPrimitiveComponent V d (η^f.q) (fieldNodeGain f u z η))) =
      (((fieldD f u z)^d-(returnCount d:F))/2*(f.q:F))*
        algebraicRootSum P (fun η => algebraicLogArea U V η (fieldNodeGain f u z η)) := by
    rw [← root_sum_const_mul,algebraicRootSum_eq_fintype,algebraicRootSum_eq_fintype]
    apply Finset.sum_congr rfl
    intro η hη
    exact hEach η
  have hArea : algebraicRootSum P (fun η => algebraicLogArea U V η (fieldNodeGain f u z η)) =
      (f.q:F)*algebraicLogArea U V (u*z) (z/u) := field_node_area f u z hu hz U V hU hV hsplit
  have hUq : U (((f.q:F)^2)⁻¹) = 0 := by
    simp [U.leibniz_inv,U.leibniz_pow]
  have hVq : V (((f.q:F)^2)⁻¹) = 0 := by
    simp [V.leibniz_inv,V.leibniz_pow]
  unfold nodePrimitiveComponent
  rw [curl_const_mul U V _ _ _ hUq hVq,curl_root_sum]
  change ((f.q:F)^2)⁻¹*algebraicRootSum P _ = _
  rw [hRoot,hArea,hJ]
  have hq : (f.q:F) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  field_simp [hq]
  <;> ring

end HarperSquare.ProveWalk
