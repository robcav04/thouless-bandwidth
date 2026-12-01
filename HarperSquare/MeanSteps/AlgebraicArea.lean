import HarperSquare.ProveWalk.FieldAxialArea

/-! Proposition 6.2, Step 3, after implicit differentiation in a
splitting field. The existing algebraic Vieta and half-step induction
is reused; restoring the forward wrap supplies its final area unit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial
namespace HarperSquare.MeanSteps
open ProveWalk
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [Algebra ℂ F]

def restoredGain (phases : ℕ → ℂ) (n : ℕ) (a b η : F) : F :=
  b*η^(-((n-1:ℕ):ℤ))*
    (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).2.eval η

lemma field_phase_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (U V : Derivation ℤ F F)
    (hU : ∀ c : ℂ, U (algebraMap ℂ F c) = 0)
    (hV : ∀ c : ℂ, V (algebraMap ℂ F c) = 0)
    (hsplit : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b m).1.Splits ∧
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b m).2.Splits) :
    algebraicRootSum
      (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).1
      (fun η => algebraicLogArea U V η (restoredGain phases n a b η)) =
        (n:F)*algebraicLogArea U V a b := by
  let P := (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).1
  let Q := (fieldAxialPair (fun j => algebraMap ℂ F (phases j)) a b n).2
  have hdata := field_pair_normalization phases n hn hp h0 a b ha hb U V hU hV
  have hP0 : P.eval 0 ≠ 0 := hdata.p_zero_ne ha
  have hPn : P ≠ 0 := by intro he; exact hP0 (by rw [he,eval_zero])
  have hPs : P.Splits := (hsplit n hn le_rfl).1
  have hcount := field_axial_area_count phases n hn hp h0 a b ha hb U V hU hV hsplit
  change polynomialRootArea U V P Q = ((n-1:ℕ):F)*algebraicLogArea U V a b at hcount
  obtain ⟨cz,hcz,hUCz,hVCz,hPzero,hQzero⟩ := hdata.constant
  have hVieta := algebraic_vieta_backward U V P P.leadingCoeff a b cz
    (fun η : P.roots.ToType => (η:F)) (leadingCoeff_ne_zero.mpr hPn) ha hcz
    hdata.p_leading.1 hdata.p_leading.2 hUCz hVCz
    (polynomial_root_nonzero P hP0) (polynomial_root_factor P hPs) hPzero
  have hEach (η : P.roots.ToType) :
      algebraicLogArea U V (η:F) (restoredGain phases n a b (η:F)) =
        algebraicLogArea U V (η:F) (Q.eval (η:F))+algebraicLogArea U V (η:F) b := by
    have hη := polynomial_root_nonzero P hP0 η
    have hroot := polynomial_root_value P hPn η
    have hQ : Q.eval (η:F) ≠ 0 := fieldAxialPair_no_common _ n hn (by simp [h0])
      (fun j hj => fieldConstant_ne_zero (phases j) (hp j hj)) a b (η:F) ha hb hη hroot
    have hr := algebraic_restore_wrap U V (η:F) b (Q.eval (η:F))
      (-((n-1:ℕ):ℤ)) hη hb hQ
    change algebraicLogArea U V (η:F) (restoredGain phases n a b (η:F))-
      algebraicLogArea U V (η:F) (Q.eval (η:F)) = _ at hr
    linear_combination hr
  change algebraicRootSum P _ = _
  rw [algebraicRootSum_eq_fintype]
  calc
    _ = polynomialRootArea U V P Q+algebraicLogArea U V a b := by
      simp_rw [hEach]
      rw [Finset.sum_add_distrib,hVieta,polynomialRootArea,algebraicRootSum_eq_fintype]
    _ = (n:F)*algebraicLogArea U V a b := by
      rw [hcount]
      have hn' : ((n-1:ℕ):F)+1 = (n:F) := by exact_mod_cast Nat.sub_add_cancel hn
      linear_combination algebraicLogArea U V a b*hn'

/-- Implicit derivatives commute with a splitting-field automorphism.
Together with the complete multiset sum, this is precisely the root
symmetry in Proposition 6.2's continuation paragraph. -/
lemma algebraic_area_aut {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (U V : Derivation ℤ K K)
    (e : L ≃ₐ[K] L) (a b : L) :
    e (algebraicLogArea (extendedDerivation U) (extendedDerivation V) a b) =
      algebraicLogArea (extendedDerivation U) (extendedDerivation V) (e a) (e b) := by
  simp only [algebraicLogArea,map_sub,map_mul,map_div₀,extendedDerivation_aut]

end HarperSquare.MeanSteps
