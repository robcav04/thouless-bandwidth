import HarperSquare.ProveWalk.AxialParameters
import HarperSquare.ProveWalk.ChartFamilies
import HarperSquare.ProveWalk.GenericSeparable

/-! Polynomial families over the localized axial parameter ring. The
specializations are complex analytic at every nonzero parameter pair,
as required for the square-free-factor charts of Proposition 6.2. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

def axialPolynomialFamily (P : Polynomial AxialParameters) (p : ℂ × ℂ) : Polynomial ℂ := by
  classical
  exact if hp : p.1 ≠ 0 ∧ p.2 ≠ 0 then P.map (axialParameterEval p hp) else 0

lemma axialPolynomialFamily_of_unit (P : Polynomial AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    axialPolynomialFamily P p = P.map (axialParameterEval p hp) := by
  simp only [axialPolynomialFamily,dif_pos hp]

lemma axialPolynomialFamily_eval_analytic (P : Polynomial AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (z : ℂ) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => (axialPolynomialFamily P v.1).eval v.2) (p,z) := by
  classical
  let G : (ℂ × ℂ) × ℂ → ℂ := fun v =>
    ∑ i ∈ P.support, axialParameterValue (P.coeff i) v.1*v.2^i
  have hG : AnalyticAt ℂ G (p,z) := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((axialParameterValue_analytic (P.coeff i) p hp).comp_of_eq analyticAt_fst rfl).mul
      (analyticAt_snd.pow i)
  have hunit : ∀ᶠ v : (ℂ × ℂ) × ℂ in 𝓝 (p,z), v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 := by
    have h1 : ContinuousAt (fun v : (ℂ × ℂ) × ℂ => v.1.1) (p,z) := continuousAt_fst.fst
    have h2 : ContinuousAt (fun v : (ℂ × ℂ) × ℂ => v.1.2) (p,z) := continuousAt_fst.snd
    filter_upwards [h1.eventually_ne hp.1,h2.eventually_ne hp.2] with v hv1 hv2
    exact ⟨hv1,hv2⟩
  apply hG.congr
  filter_upwards [hunit] with v hv
  rw [axialPolynomialFamily_of_unit P v.1 hv,Polynomial.eval_map,
    Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [axialParameterEval_eq_value]

lemma axialPolynomialFamily_degree_eventually (P : Polynomial AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hLead : axialParameterEval p hp P.leadingCoeff ≠ 0) :
    ∀ᶠ s in 𝓝 p, (axialPolynomialFamily P s).natDegree = P.natDegree := by
  have hL : axialParameterValue P.leadingCoeff p ≠ 0 := by
    rwa [axialParameterEval_eq_value] at hLead
  have hle := (axialParameterValue_analytic P.leadingCoeff p hp).continuousAt.eventually_ne hL
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2,hle] with s hs1 hs2 hls
  rw [axialPolynomialFamily_of_unit P s ⟨hs1,hs2⟩]
  exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (axialParameterEval s ⟨hs1,hs2⟩)
    (by rwa [axialParameterEval_eq_value])

lemma axialPolynomialFamily_C_charts (r : AxialParameters) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : PolynomialChartFamily (axialPolynomialFamily (C r)) p := by
  apply (polynomialChartFamily_const (axialParameterValue r) p).congr
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2] with s hs1 hs2
  rw [axialPolynomialFamily_of_unit _ s ⟨hs1,hs2⟩,Polynomial.map_C,
    axialParameterEval_eq_value]

lemma axialPolynomialFamily_mul (P Q : Polynomial AxialParameters) :
    axialPolynomialFamily (P*Q) = fun s => axialPolynomialFamily P s*axialPolynomialFamily Q s := by
  classical
  funext s
  by_cases hs : s.1 ≠ 0 ∧ s.2 ≠ 0
  · simp only [axialPolynomialFamily,dif_pos hs,Polynomial.map_mul]
  · simp only [axialPolynomialFamily,dif_neg hs,mul_zero]

end HarperSquare.ProveWalk
