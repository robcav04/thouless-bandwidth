import HarperSquare.ProveWalk.PolynomialRootArea
import HarperSquare.ProveWalk.FieldAxialModel

/-! Proposition 6.2, Steps 1--3: normalizations of the
literal cleared pair and its one-unit area increment, in the finite
splitting field used by Corollary B.3. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

structure RootAreaNormalization (U V : Derivation ℤ F F) (a : F) (P Q : F[X]) : Prop where
  constant : ∃ cz : F, cz ≠ 0 ∧ U cz = 0 ∧ V cz = 0 ∧ P.eval 0 = a*cz ∧ Q.eval 0 = cz
  p_leading : U P.leadingCoeff = 0 ∧ V P.leadingCoeff = 0
  q_leading : U Q.leadingCoeff = 0 ∧ V Q.leadingCoeff = 0

lemma RootAreaNormalization.p_zero_ne {U V : Derivation ℤ F F} {a : F} {P Q : F[X]}
    (h : RootAreaNormalization U V a P Q) (ha : a ≠ 0) : P.eval 0 ≠ 0 := by
  obtain ⟨cz,hcz,hU,hV,hP,hQ⟩ := h.constant
  rw [hP]
  exact mul_ne_zero ha hcz

lemma RootAreaNormalization.q_zero_ne {U V : Derivation ℤ F F} {a : F} {P Q : F[X]}
    (h : RootAreaNormalization U V a P Q) : Q.eval 0 ≠ 0 := by
  obtain ⟨cz,hcz,hU,hV,hP,hQ⟩ := h.constant
  rwa [hQ]

lemma RootAreaNormalization.q_zero_fixed {U V : Derivation ℤ F F} {a : F} {P Q : F[X]}
    (h : RootAreaNormalization U V a P Q) : U (Q.eval 0) = 0 ∧ V (Q.eval 0) = 0 := by
  obtain ⟨cz,hcz,hU,hV,hP,hQ⟩ := h.constant
  rw [hQ]
  exact ⟨hU,hV⟩

lemma field_pair_first_halfstep (phases : ℕ → F) (a b η : F) (n : ℕ)
    (hP : (fieldAxialPair phases a b (n+1)).1.eval η = 0) :
    (fieldAxialPair phases a b (n+2)).2.eval η =
      b*η*(fieldAxialPair phases a b (n+1)).2.eval η := by
  change (C b*X*(fieldAxialPair phases a b (n+1)).2+
    (X-C ((phases (n+1))⁻¹/a))*(fieldAxialPair phases a b (n+1)).1).eval η = _
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,hP,mul_zero,add_zero]

lemma field_pair_second_halfstep (phases : ℕ → F) (a b η : F) (n : ℕ)
    (hQ : (fieldAxialPair phases a b (n+2)).2.eval η = 0) :
    (fieldAxialPair phases a b (n+2)).1.eval η =
      η/b*(fieldAxialPair phases a b (n+1)).1.eval η := by
  change (C b⁻¹*X*(fieldAxialPair phases a b (n+1)).1+
    (C a-C (phases (n+1))*X)*(fieldAxialPair phases a b (n+2)).2).eval η = _
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,hQ,mul_zero,add_zero]
  ring

lemma field_pair_normalization [Algebra ℂ F] (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (U V : Derivation ℤ F F) (hU : ∀ c : ℂ, U (algebraMap ℂ F c) = 0)
    (hV : ∀ c : ℂ, V (algebraMap ℂ F c) = 0) :
    RootAreaNormalization U V a
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).1
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).2 := by
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hdP,hdQ,hlP,hlQ,hQ0,hP0⟩ :=
    fieldAxialPair_degree_data phases n hn hp h0 a b ha hb
  refine ⟨⟨algebraMap ℂ F cz,fieldConstant_ne_zero cz hcz,hU cz,hV cz,hP0,hQ0⟩,?_,?_⟩
  · rw [hlP]
    exact ⟨hU cm,hV cm⟩
  · rw [hlQ]
    exact ⟨hU cp,hV cp⟩

lemma polynomial_root_area_full_step (U V : Derivation ℤ F F) (P Q Pnew Qnew : F[X])
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hOld : RootAreaNormalization U V a P Q) (hNew : RootAreaNormalization U V a Pnew Qnew)
    (hP : P.Splits) (hPn : Pnew.Splits) (hQn : Qnew.Splits)
    (hnoOld : ∀ η : F, η ≠ 0 → P.eval η = 0 → Q.eval η ≠ 0)
    (hnoNew : ∀ η : F, η ≠ 0 → Pnew.eval η = 0 → Qnew.eval η ≠ 0)
    (hFirst : ∀ η : F, P.eval η = 0 → Qnew.eval η = b*η*Q.eval η)
    (hSecond : ∀ η : F, Qnew.eval η = 0 → Pnew.eval η = η/b*P.eval η) :
    polynomialRootArea U V Pnew Qnew-polynomialRootArea U V P Q = algebraicLogArea U V a b := by
  have hP0 := hOld.p_zero_ne ha
  have hPn0 := hNew.p_zero_ne ha
  have hQn0 := hNew.q_zero_ne
  have hPnz : P ≠ 0 := by intro he; exact hP0 (by rw [he,eval_zero])
  have hPnnz : Pnew ≠ 0 := by intro he; exact hPn0 (by rw [he,eval_zero])
  have hQnnz : Qnew ≠ 0 := by intro he; exact hQn0 (by rw [he,eval_zero])
  have hNoHalf (η : F) (hη : η ≠ 0) (hroot : P.eval η = 0) : Qnew.eval η ≠ 0 := by
    rw [hFirst η hroot]
    exact mul_ne_zero (mul_ne_zero hb hη) (hnoOld η hη hroot)
  have hReverse (η : Qnew.roots.ToType) : P.eval (η:F) ≠ 0 := by
    intro he
    exact hNoHalf (η:F) (polynomial_root_nonzero Qnew hQn0 η) he
      (polynomial_root_value Qnew hQnnz η)
  have hExNew := polynomial_root_area_exchange U V Pnew Qnew hPn hQn hPn0 hQn0
    hNew.p_leading.1 hNew.p_leading.2 hNew.q_zero_fixed.1 hNew.q_zero_fixed.2
    (fun η => hnoNew (η:F) (polynomial_root_nonzero Pnew hPn0 η)
      (polynomial_root_value Pnew hPnnz η))
  have hExOld := polynomial_root_area_exchange U V P Qnew hP hQn hP0 hQn0
    hOld.p_leading.1 hOld.p_leading.2 hNew.q_zero_fixed.1 hNew.q_zero_fixed.2
    (fun η => hNoHalf (η:F) (polynomial_root_nonzero P hP0 η) (polynomial_root_value P hPnz η))
  obtain ⟨cz,hcz,hUCz,hVCz,hPzero,hQzero⟩ := hOld.constant
  have hA := polynomial_area_first_halfstep U V P Q Qnew a b cz hP ha hb hcz
    hOld.p_leading.1 hOld.p_leading.2 hUCz hVCz hPzero
    (fun η => hnoOld (η:F) (polynomial_root_nonzero P hP0 η) (polynomial_root_value P hPnz η))
    (fun η => hFirst (η:F) (polynomial_root_value P hPnz η))
  have hB := polynomial_area_second_halfstep U V Qnew P Pnew b hQn hb hQn0
    hNew.q_leading.1 hNew.q_leading.2 hNew.q_zero_fixed.1 hNew.q_zero_fixed.2 hReverse
    (fun η => hSecond (η:F) (polynomial_root_value Qnew hQnnz η))
  linear_combination hExNew-hExOld+hA+hB

end HarperSquare.ProveWalk
