import HarperSquare.MeanSteps.RationalContinuation

/-! Proposition 6.2: identify the rationally descended form with any
complete root list. Multiset factorization preserves all multiplicities,
including at collisions. No distinct-root hypothesis is introduced. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial
namespace HarperSquare.MeanSteps
open ProveWalk

lemma restoredGain_map {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (φ : K →+* L) (hC : ∀ c : ℂ, φ (algebraMap ℂ K c) = algebraMap ℂ L c)
    (phases : ℕ → ℂ) (n : ℕ) (a b η : K) :
    φ (restoredGain phases n a b η) = restoredGain phases n (φ a) (φ b) (φ η) := by
  unfold restoredGain
  rw [map_mul,map_mul,map_zpow₀,← Polynomial.eval_map_apply]
  have hm := (fieldAxialPair_map_hom φ (fun j => algebraMap ℂ K (phases j)) n a b).2
  simpa only [hC] using congrArg (fun Q : Polynomial L => φ b*(φ η)^(-((n-1:ℕ):ℤ))*Q.eval (φ η)) hm

lemma root_sum_factorization {F ι : Type*} [Field F] [Fintype ι]
    (P : F[X]) (c : F) (hc : c ≠ 0) (η : ι → F)
    (hr : P = C c*∏ i, (X-C (η i))) (G : F → F) :
    algebraicRootSum P G = ∑ i, G (η i) := by
  classical
  unfold algebraicRootSum
  rw [hr,Polynomial.roots_C_mul _ hc,Finset.prod_eq_multiset_prod]
  have he := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map η)
  simp only [Multiset.map_map,Function.comp_def] at he
  rw [he,Multiset.map_map]
  rfl

lemma phase_area_complete_roots {K ι : Type*} [Field K] [CharZero K] [Algebra ℂ K] [Fintype ι]
    (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (U V : Derivation ℤ K K)
    (hU : ∀ c : ℂ, U (algebraMap ℂ K c) = 0)
    (hV : ∀ c : ℂ, V (algebraMap ℂ K c) = 0)
    (c : K) (hc : c ≠ 0) (η gain : ι → K)
    (hr : (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).1 =
      C c*∏ i, (X-C (η i)))
    (hg : ∀ i, gain i = restoredGain phases n a b (η i)) :
    (∑ i, algebraicLogArea U V (η i) (gain i)) = (n:K)*algebraicLogArea U V a b := by
  classical
  let L := PhaseField phases n a b
  letI : FiniteDimensional K L := inferInstance
  obtain ⟨r,hrvalue,hrsum⟩ := phase_area_rational_identity phases n hn hp h0 a b ha hb U V hU hV
  have hC (c : ℂ) : algebraMap K L (algebraMap ℂ K c) = algebraMap ℂ L c :=
    (IsScalarTower.algebraMap_apply ℂ K L c).symm
  have hfactor :
      (fieldAxialPair (fun j => algebraMap ℂ L (phases j))
        (algebraMap K L a) (algebraMap K L b) n).1 =
      C (algebraMap K L c)*∏ i, (X-C (algebraMap K L (η i))) := by
    rw [← (mapped_phase_pairs (L := L) phases n a b).1,hr]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X]
  rw [root_sum_factorization _ _ ((map_ne_zero (algebraMap K L)).mpr hc) _ hfactor] at hrsum
  apply (algebraMap K L).injective
  rw [← hrvalue]
  calc
    _ = ∑ i, algebraicLogArea (extendedDerivation U) (extendedDerivation V)
        (algebraMap K L (η i)) (algebraMap K L (gain i)) := by
      rw [map_sum]
      simp only [algebraicLogArea_extended]
    _ = algebraMap K L r := by
      simp_rw [hg,restoredGain_map (algebraMap K L) hC]
      exact hrsum.symm

end HarperSquare.MeanSteps
