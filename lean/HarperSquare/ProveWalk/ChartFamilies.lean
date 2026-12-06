import HarperSquare.ProveWalk.PolynomialCharts

/-! Assemble the square-free factor charts, retaining multiplicities, for
the generic-root argument in Proposition 6.2. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

def PolynomialChartFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E → Polynomial ℂ) (p : E) : Prop :=
  ∃ n : ℕ, ∃ η : Fin n → E → ℂ,
    (∀ i, AnalyticAt ℂ (η i) p ∧ η i p ≠ 0) ∧
    ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ i, (X-C (η i s))

lemma polynomialChartFamily_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : E → ℂ) (p : E) : PolynomialChartFamily (fun s => C (c s)) p := by
  refine ⟨0, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · exact Filter.Eventually.of_forall (fun s => by simp)

lemma PolynomialChartFamily.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P Q : E → Polynomial ℂ} {p : E}
    (hP : PolynomialChartFamily P p) (hQ : PolynomialChartFamily Q p) :
    PolynomialChartFamily (fun s => P s*Q s) p := by
  classical
  obtain ⟨n,η,hη,hPf⟩ := hP
  obtain ⟨m,ζ,hζ,hQf⟩ := hQ
  let χ : Fin (n+m) → E → ℂ := Fin.addCases η ζ
  refine ⟨n+m,χ,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [χ,Fin.addCases_left] using hη i
    · simpa only [χ,Fin.addCases_right] using hζ i
  · filter_upwards [hPf,hQf] with s hp hq
    calc
      P s*Q s = (C (P s).leadingCoeff*∏ i, (X-C (η i s)))*
          (C (Q s).leadingCoeff*∏ i, (X-C (ζ i s))) := congrArg₂ HMul.hMul hp hq
      _ = (C (P s).leadingCoeff*C (Q s).leadingCoeff)*
          ((∏ i, (X-C (η i s)))*(∏ i, (X-C (ζ i s)))) := by ring
      _ = _ := by
        rw [leadingCoeff_mul,C_mul,Fin.prod_univ_add]
        simp only [χ,Fin.addCases_left,Fin.addCases_right]

lemma PolynomialChartFamily.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P Q : E → Polynomial ℂ} {p : E} (hP : PolynomialChartFamily P p)
    (hPQ : P =ᶠ[𝓝 p] Q) : PolynomialChartFamily Q p := by
  obtain ⟨n,η,hη,hPf⟩ := hP
  refine ⟨n,η,hη,?_⟩
  filter_upwards [hPQ,hPf] with s hs hf
  rw [← hs]
  exact hf

lemma PolynomialChartFamily.of_natDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → Polynomial ℂ} {p : E} (hP : PolynomialChartFamily P p)
    (d : ℕ) (hd : (P p).natDegree = d) (hP0 : P p ≠ 0) :
    ∃ η : Fin d → E → ℂ, (∀ i, AnalyticAt ℂ (η i) p ∧ η i p ≠ 0) ∧
      ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ i, (X-C (η i s)) := by
  obtain ⟨n,η,hη,hPf⟩ := hP
  have hh := congrArg Polynomial.natDegree hPf.self_of_nhds
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hP0),
    natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin] at hh
  have hn : n = d := hh.symm.trans hd
  cases hn
  exact ⟨η,hη,hPf⟩

end HarperSquare.ProveWalk
