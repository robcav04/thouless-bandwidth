import HarperSquare.Core
import HarperSquare.ProveWalk.AnalyticRoots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! From simple node charts to a full local polynomial factorization.
This supplies the square-free case of the chart step in Proposition 6.2. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

lemma factorization_of_distinct_roots (n : ℕ) (P : Polynomial ℂ) (z : Fin n → ℂ)
    (hdeg : P.natDegree = n) (hz : Function.Injective z) (hroot : ∀ i, P.eval (z i) = 0) :
    P = C P.leadingCoeff*∏ i, (X-C (z i)) := by
  have hdvd : (∏ i, (X-C (z i))) ∣ P :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hz)
      (fun i => dvd_iff_isRoot.mpr (hroot i))
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C z Finset.univ) hdvd
  simp only [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  exact hdeg.le

lemma local_factorization_of_root_charts {E : Type*} [TopologicalSpace E]
    (n : ℕ) (P : E → Polynomial ℂ) (p : E) (η : Fin n → E → ℂ)
    (hcont : ∀ i, ContinuousAt (η i) p) (hinj : Function.Injective (fun i => η i p))
    (hroot : ∀ i, ∀ᶠ s in 𝓝 p, (P s).eval (η i s) = 0)
    (hdeg : ∀ᶠ s in 𝓝 p, (P s).natDegree = n) :
    ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ i, (X-C (η i s)) := by
  have hne (i j : Fin n) : ∀ᶠ s in 𝓝 p, η i s = η j s → i = j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun s _ => hij)
    · have hh := ((hcont i).sub (hcont j)).eventually_ne (sub_ne_zero.mpr (hinj.ne hij))
      filter_upwards [hh] with s hs hsame
      exact False.elim (hs (sub_eq_zero.mpr hsame))
  have hpair : ∀ᶠ s in 𝓝 p, ∀ i j, η i s = η j s → i = j :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => hne i j))
  have hroots : ∀ᶠ s in 𝓝 p, ∀ i, (P s).eval (η i s) = 0 := Filter.eventually_all.mpr hroot
  filter_upwards [hdeg, hpair, hroots] with s hd hs hr
  exact factorization_of_distinct_roots n (P s) (fun i => η i s) hd (fun i j h => hs i j h) hr

lemma analytic_polynomial_root_charts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (n : ℕ) (P : E → Polynomial ℂ) (p : E) (z : Fin n → ℂ)
    (hz : Function.Injective z) (hroot : ∀ i, (P p).eval (z i) = 0)
    (hderiv : ∀ i, (P p).derivative.eval (z i) ≠ 0)
    (hA : ∀ i, AnalyticAt ℂ (fun v : E × ℂ => (P v.1).eval v.2) (p,z i))
    (hdeg : ∀ᶠ s in 𝓝 p, (P s).natDegree = n) :
    ∃ η : Fin n → E → ℂ, (∀ i, η i p = z i ∧ AnalyticAt ℂ (η i) p) ∧
      ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ i, (X-C (η i s)) := by
  have hex := fun i => analytic_simple_root_complex
    (fun v : E × ℂ => (P v.1).eval v.2) p (z i) ((P p).derivative.eval (z i))
    (hA i) (hroot i) ((P p).hasDerivAt (z i)) (hderiv i)
  choose η hη hηa hηr hηu using hex
  refine ⟨η, fun i => ⟨hη i, hηa i⟩, ?_⟩
  apply local_factorization_of_root_charts n P p η (fun i => (hηa i).continuousAt)
  · intro i j hij
    apply hz
    simpa only [hη] using hij
  · exact hηr
  · exact hdeg

/-- A separable fibre, constant local degree, and a nonzero constant term
give a complete family of nonzero analytic root charts. -/
lemma analytic_charts_of_separable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (n : ℕ) (P : E → Polynomial ℂ) (p : E)
    (hsep : (P p).Separable) (hconst : (P p).eval 0 ≠ 0)
    (hA : ∀ z : ℂ, AnalyticAt ℂ (fun v : E × ℂ => (P v.1).eval v.2) (p,z))
    (hdeg : ∀ᶠ s in 𝓝 p, (P s).natDegree = n) :
    ∃ η : Fin n → E → ℂ, (∀ i, AnalyticAt ℂ (η i) p ∧ η i p ≠ 0) ∧
      ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ i, (X-C (η i s)) := by
  classical
  have hP0 : P p ≠ 0 := by
    intro h
    exact hconst (by rw [h, eval_zero])
  let s : Finset ℂ := (P p).roots.toFinset
  have hs : s.card = n := by
    dsimp only [s]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits (P p)).natDegree_eq_card_roots]
    exact hdeg.self_of_nhds
  let e : s ≃ Fin n := Finset.equivFinOfCardEq hs
  let z : Fin n → ℂ := fun i => (e.symm i).val
  have hz : Function.Injective z := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  have hroot : ∀ i, (P p).eval (z i) = 0 := by
    intro i
    exact (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp (e.symm i).prop)
  have hderiv : ∀ i, (P p).derivative.eval (z i) ≠ 0 := by
    intro i
    exact hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot i)
  obtain ⟨η,hη,hfactor⟩ := analytic_polynomial_root_charts n P p z hz hroot hderiv
    (fun i => hA (z i)) hdeg
  refine ⟨η, ?_, hfactor⟩
  intro i
  refine ⟨(hη i).2, ?_⟩
  intro hi
  apply hconst
  have h := hroot i
  rw [← (hη i).1, hi] at h
  exact h

end HarperSquare.ProveWalk
