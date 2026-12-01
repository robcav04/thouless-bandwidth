import HarperSquare.ProveCircuit.NodeFactorCharts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter UniqueFactorizationMonoid
namespace HarperSquare.ProveCircuit

lemma specialize_prod {ι : Type*} (S : Finset ι) (F : ι → Polynomial RationalPair) :
    ∀ᶠ p in rationalFilter, specialize (∏ j ∈ S, F j) p = ∏ j ∈ S, specialize (F j) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using specialize_one
  | @insert j S hj ih =>
    filter_upwards [ih,specialize_mul (F j) (∏ k ∈ S,F k)] with p hp hm
    simpa only [Finset.prod_insert hj,hp] using hm

lemma specialize_monic (P : Polynomial RationalPair) (hP : P.Monic) :
    ∀ᶠ p in rationalFilter, (specialize P p).Monic := by
  filter_upwards [specialize_degree P hP.ne_zero,rationalValue_one] with p hd h1
  change (specialize P p).leadingCoeff = 1
  rw [hd.2,hP.leadingCoeff,h1]

/-- Proposition 6.2: separate irreducible (hence square-free in
characteristic zero) factors. The list retains each factor's multiplicity. -/
lemma rational_factor_list (P : Polynomial RationalPair) (hP : P ≠ 0) :
    ∃ m : ℕ, ∃ F : Fin m → Polynomial RationalPair,
      (∀ j, (F j).Monic ∧ (F j).Separable) ∧
      P = C P.leadingCoeff * ∏ j,F j ∧ (∑ j,(F j).natDegree) = P.natDegree := by
  classical
  let L := (normalizedFactors P).toList
  let F : Fin L.length → Polynomial RationalPair := L.get
  have hF (j : Fin L.length) : (F j).Monic ∧ (F j).Separable := by
    have hj : F j ∈ normalizedFactors P := by
      exact Multiset.mem_toList.mp (List.get_mem L j)
    have hh := (Polynomial.mem_normalizedFactors_iff hP).mp hj
    exact ⟨hh.2.1,hh.1.separable⟩
  have hprod : (∏ j,F j) = (normalizedFactors P).prod := by
    rw [← List.prod_ofFn, List.ofFn_get]
    exact Multiset.prod_toList _
  have he : P = C P.leadingCoeff * ∏ j,F j := by
    rw [hprod]
    exact (Polynomial.leadingCoeff_mul_prod_normalizedFactors P).symm
  refine ⟨L.length,F,hF,he,?_⟩
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hP),
    Polynomial.natDegree_prod_of_monic Finset.univ F (fun j _ => (hF j).1)] at hd
  exact hd.symm

/-- The analytic factorisation locus in Proposition 6.2. On one open
dense set all square-free factors have analytic coefficients, stable
degree, and simple roots. Their local root charts are then concatenated,
retaining every repeated factor and therefore every root multiplicity. -/
theorem rational_polynomial_charts (P : Polynomial RationalPair) (hP : P ≠ 0) :
    ∃ U : Set Point, IsOpen U ∧ Dense U ∧
      ∀ p ∈ U, ∃ η : Fin P.natDegree → Point → ℂ,
        (∀ j, AnalyticAt ℂ (η j) p) ∧
        (∀ᶠ s in 𝓝 p, specialize P s =
          C (specialize P s).leadingCoeff * ∏ j,(X-C (η j s))) := by
  classical
  obtain ⟨m,F,hF,hprod,hdeg⟩ := rational_factor_list P hP
  have hfactor (j : Fin m) : ∀ᶠ p in rationalFilter,
      (specialize (F j) p).Monic ∧ (specialize (F j) p).Separable ∧
      (specialize (F j) p).natDegree = (F j).natDegree ∧
      ∀ k ∈ (polynomialLift (F j)).support, AnalyticAt ℂ ((polynomialLift (F j)).coeff k) p := by
    have ha : ∀ᶠ p in rationalFilter,
        ∀ k : (polynomialLift (F j)).support,
          AnalyticAt ℂ ((polynomialLift (F j)).coeff k.val) p :=
      eventually_all.mpr (fun k => by
        simpa only [polynomialLift_coeff] using rationalValue_analytic ((F j).coeff k.val))
    filter_upwards [specialize_monic _ (hF j).1,specialize_separable _ (hF j).2,
      specialize_degree _ (hF j).1.ne_zero,ha] with p hm hs hd ha
    exact ⟨hm,hs,hd.1,fun k hk => ha ⟨k,hk⟩⟩
  have he : ∀ᶠ p in rationalFilter,
      specialize P p = C (specialize P p).leadingCoeff * ∏ j,specialize (F j) p := by
    filter_upwards [specialize_mul (C P.leadingCoeff) (∏ j,F j),specialize_prod Finset.univ F,
      specialize_degree P hP] with p hm hp hd
    have h := congrArg (fun Q => specialize Q p) hprod
    rw [hm,specialize_C,hp] at h
    simpa only [hd.2] using h
  obtain ⟨U,hUo,hUd,hU⟩ := rationalFilter_open_dense (he.and (eventually_all.mpr hfactor))
  refine ⟨U,hUo,hUd,?_⟩
  intro p hp
  have hex (j : Fin m) : ∃ θ : Fin (F j).natDegree → Point → ℂ,
      (∀ k, AnalyticAt ℂ (θ k) p) ∧
      ∀ᶠ s in 𝓝 p, specialize (F j) s =
        C (specialize (F j) s).leadingCoeff * ∏ k,(X-C (θ k s)) := by
    apply polynomial_local_charts (polynomialLift (F j)) p (F j).natDegree
    · exact (hU p hp).2 j |>.2.2.2
    · exact ((hU p hp).2 j).1.ne_zero
    · exact ((hU p hp).2 j).2.1
    · filter_upwards [hUo.mem_nhds hp] with s hs
      exact ((hU s hs).2 j).2.2.1
  choose θ hθa hθp using hex
  have hcard : Fintype.card (Σ j : Fin m, Fin (F j).natDegree) = P.natDegree := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hdeg
  let e : Fin P.natDegree ≃ (Σ j : Fin m, Fin (F j).natDegree) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let η : Fin P.natDegree → Point → ℂ := fun k => θ (e k).1 (e k).2
  refine ⟨η,fun k => hθa (e k).1 (e k).2,?_⟩
  filter_upwards [hUo.mem_nhds hp,eventually_all.mpr hθp] with s hs hθs
  have hj (j : Fin m) : specialize (F j) s = ∏ k,(X-C (θ j k s)) := by
    have h1 := ((hU s hs).2 j).1.leadingCoeff
    simpa only [h1,Polynomial.C_1,one_mul] using hθs j
  have hrootprod : (∏ j, ∏ k,(X-C (θ j k s))) = ∏ k,(X-C (η k s)) := by
    let Ψ : (Σ j : Fin m, Fin (F j).natDegree) → Polynomial ℂ :=
      fun t => X-C (θ t.1 t.2 s)
    have hσ : (∏ j, ∏ k,(X-C (θ j k s))) = ∏ t, Ψ t :=
      (Fintype.prod_sigma (f := Ψ)).symm
    exact hσ.trans (Fintype.prod_equiv e.symm Ψ _ (fun j => by
      dsimp only [Ψ,η]
      rw [show e (e.symm j) = j from e.apply_symm_apply j]))
  have h := (hU s hs).1
  simp only [hj] at h
  rw [hrootprod] at h
  exact h

end HarperSquare.ProveCircuit


