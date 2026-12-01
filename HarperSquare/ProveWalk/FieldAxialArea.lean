import HarperSquare.ProveWalk.AxialAreaStep
import HarperSquare.ProveWalk.FieldNodeWraps

/-! Proposition 6.2, Steps 1--3, for the actual algebraic
node family used in Corollary B.3. The half-step induction adds n-1
area units; restoring the east wrap adds the last unit. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [Algebra ℂ F]

lemma field_axial_area_count (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (U V : Derivation ℤ F F)
    (hU : ∀ c : ℂ, U (algebraMap ℂ F c) = 0) (hV : ∀ c : ℂ, V (algebraMap ℂ F c) = 0)
    (hsplit : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b m).1.Splits ∧
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b m).2.Splits) :
    polynomialRootArea U V
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).1
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).2 =
        ((n-1:ℕ):F)*algebraicLogArea U V a b := by
  revert hn hp hsplit
  induction n using Nat.twoStepInduction with
  | zero => intro hn; omega
  | one =>
    intro hn hp hsplit
    -- The launch pair is (a-X,1), hence its initial area is zero.
    simp [fieldAxialPair,polynomialRootArea,algebraicRootSum,algebraicLogArea]
  | more n ih₀ ih₁ =>
    intro hn hp hsplit
    have ih := ih₁ (by omega) (fun j hj => hp j (by omega))
      (fun m hm hm' => hsplit m hm (by omega))
    have hOld := field_pair_normalization phases (n+1) (by omega)
      (fun j hj => hp j (by omega)) h0 a b ha hb U V hU hV
    have hNew := field_pair_normalization phases (n+2) (by omega) hp h0 a b ha hb U V hU hV
    have hStep :
        polynomialRootArea U V
          (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b (n+2)).1
          (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b (n+2)).2-
        polynomialRootArea U V
          (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b (n+1)).1
          (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b (n+1)).2 = algebraicLogArea U V a b := by
      -- Both exchanges and the two half-steps, with the Vieta products.
      apply polynomial_root_area_full_step U V _ _ _ _ a b ha hb hOld hNew
        (hsplit (n+1) (by omega) (by omega)).1
        (hsplit (n+2) (by omega) le_rfl).1 (hsplit (n+2) (by omega) le_rfl).2
      · intro η hη hP
        exact fieldAxialPair_no_common _ (n+1) (by omega) (by simp [h0])
          (fun j hj => fieldConstant_ne_zero (phases j) (hp j (by omega))) a b η ha hb hη hP
      · intro η hη hP
        exact fieldAxialPair_no_common _ (n+2) (by omega) (by simp [h0])
          (fun j hj => fieldConstant_ne_zero (phases j) (hp j hj)) a b η ha hb hη hP
      · intro η hP
        exact field_pair_first_halfstep _ a b η n hP
      · intro η hQ
        exact field_pair_second_halfstep _ a b η n hQ
    rw [show n+1-1 = n by omega] at ih
    rw [show n+2-1 = n+1 by omega,Nat.cast_add,Nat.cast_one]
    linear_combination hStep+ih

lemma field_node_area (f : Flux) (u z : F) (hu : u ≠ 0) (hz : z ≠ 0)
    (U V : Derivation ℤ F F)
    (hU : ∀ c : ℂ, U (algebraMap ℂ F c) = 0) (hV : ∀ c : ℂ, V (algebraMap ℂ F c) = 0)
    (hsplit : ∀ m : ℕ, 1 ≤ m → m ≤ f.q →
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) m).1.Splits ∧
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) m).2.Splits) :
    algebraicRootSum (fieldNodePolynomial f u z)
      (fun η => algebraicLogArea U V η (fieldNodeGain f u z η)) =
        (f.q:F)*algebraicLogArea U V (u*z) (z/u) := by
  let P := fieldNodePolynomial f u z
  let Q := (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) f.q).2
  have ha := mul_ne_zero hu hz
  have hb := div_ne_zero hz hu
  have hp : ∀ j, j < f.q → omega f^j ≠ 0 := fun j hj => pow_ne_zero _ (Complex.exp_ne_zero _)
  have hdata := field_pair_normalization (fun j => omega f^j) f.q f.q_pos hp (by simp)
    (u*z) (z/u) ha hb U V hU hV
  have hP0 : P.eval 0 ≠ 0 := hdata.p_zero_ne ha
  have hPn : P ≠ 0 := by intro he; exact hP0 (by rw [he,eval_zero])
  have hPs : P.Splits := (hsplit f.q f.q_pos le_rfl).1
  have hcount := field_axial_area_count (fun j => omega f^j) f.q f.q_pos hp (by simp)
    (u*z) (z/u) ha hb U V hU hV hsplit
  change polynomialRootArea U V P Q = ((f.q-1:ℕ):F)*algebraicLogArea U V (u*z) (z/u) at hcount
  obtain ⟨cz,hcz,hUCz,hVCz,hPzero,hQzero⟩ := hdata.constant
  have hVieta := algebraic_vieta_backward U V P P.leadingCoeff (u*z) (z/u) cz
    (fun η : P.roots.ToType => (η:F)) (leadingCoeff_ne_zero.mpr hPn) ha hcz
    hdata.p_leading.1 hdata.p_leading.2 hUCz hVCz
    (polynomial_root_nonzero P hP0) (polynomial_root_factor P hPs) hPzero
  have hEach (η : P.roots.ToType) :
      algebraicLogArea U V (η:F) (fieldNodeGain f u z (η:F)) =
        algebraicLogArea U V (η:F) (Q.eval (η:F))+algebraicLogArea U V (η:F) (z/u) := by
    have hη := polynomial_root_nonzero P hP0 η
    have hroot := polynomial_root_value P hPn η
    have hQ : Q.eval (η:F) ≠ 0 := fieldAxialPair_no_common _ f.q f.q_pos (by simp)
      (fun j hj => fieldConstant_ne_zero (omega f^j) (hp j hj)) (u*z) (z/u) (η:F) ha hb hη hroot
    have hGain : fieldNodeGain f u z (η:F) =
        (z/u)*(η:F)^(-((f.q-1:ℕ):ℤ))*Q.eval (η:F) := by
      dsimp only [Q]
      rw [fieldNodeGain_eq_cleared f u z (η:F) hu hz hη]
      simp only [zpow_neg,zpow_natCast,div_eq_mul_inv]
      ring
    have hr := algebraic_restore_wrap U V (η:F) (z/u) (Q.eval (η:F))
      (-((f.q-1:ℕ):ℤ)) hη hb hQ
    rw [← hGain] at hr
    linear_combination hr
  change algebraicRootSum P (fun η => algebraicLogArea U V η (fieldNodeGain f u z η)) = _
  rw [algebraicRootSum_eq_fintype]
  calc
    _ = (∑ η : P.roots.ToType, algebraicLogArea U V (η:F) (Q.eval (η:F)))+
        (∑ η : P.roots.ToType, algebraicLogArea U V (η:F) (z/u)) := by
      simp_rw [hEach]
      rw [Finset.sum_add_distrib]
    _ = polynomialRootArea U V P Q+algebraicLogArea U V (u*z) (z/u) := by
      rw [hVieta,polynomialRootArea,algebraicRootSum_eq_fintype]
    _ = ((f.q-1:ℕ):F)*algebraicLogArea U V (u*z) (z/u)+algebraicLogArea U V (u*z) (z/u) := by
      rw [hcount]
    _ = (f.q:F)*algebraicLogArea U V (u*z) (z/u) := by
      have hq : ((f.q-1:ℕ):F)+1 = (f.q:F) := by
        norm_cast
        exact Nat.sub_add_cancel f.q_pos
      linear_combination algebraicLogArea U V (u*z) (z/u)*hq

end HarperSquare.ProveWalk
