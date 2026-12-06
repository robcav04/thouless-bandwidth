import HarperSquare.ProveWalk.NodeCertificate
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Multiset.Fintype

/-! Proposition 6.5, Step 2: complete local root lists agree
with multiplicity at chart boundaries. Their indices therefore match by
a permutation; simplicity of the entire node polynomial is unnecessary. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

lemma permutation_of_multiset_values {ι β : Type*} [Fintype ι]
    (a b : ι → β) (he : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ σ : Equiv.Perm ι, ∀ i, a i = b (σ i) := by
  classical
  have hcard (y : β) : Fintype.card {i // a i = y} = Fintype.card {i // b i = y} := by
    have hh := congrArg (Multiset.count y) he
    simpa only [Multiset.count_map,Fintype.card_subtype,Finset.card_def,Finset.filter_val,
      eq_comm] using hh
  let e : ∀ y : β, {i // a i = y} ≃ {i // b i = y} := fun y => Fintype.equivOfCardEq (hcard y)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

lemma roots_of_complete_factorization {ι : Type*} [Fintype ι]
    (P : Polynomial ℂ) (hP : P ≠ 0) (a : ι → ℂ)
    (he : P = C P.leadingCoeff*∏ i, (X-C (a i))) :
    P.roots = Finset.univ.val.map a := by
  classical
  rw [he,Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hP)]
  rw [Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map,Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a))

lemma match_complete_root_lists {ι : Type*} [Fintype ι]
    (P : Polynomial ℂ) (hP : P ≠ 0) (a b : ι → ℂ)
    (ha : P = C P.leadingCoeff*∏ i, (X-C (a i)))
    (hb : P = C P.leadingCoeff*∏ i, (X-C (b i))) :
    ∃ σ : Equiv.Perm ι, ∀ i, a i = b (σ i) := by
  apply permutation_of_multiset_values
  exact (roots_of_complete_factorization P hP a ha).symm.trans
    (roots_of_complete_factorization P hP b hb)

end HarperSquare.ProveWalk
