import HarperSquare.ProveWalk.DisplacedTurn
import HarperSquare.ProveWalk.NodeTimeCharts

/-! Proposition 6.5, Step 2: a nonzero localized certificate
supplies the actual backward-node charts on the displaced turn. Roots
are counted with their original multiplicities. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

lemma PolynomialChartFamily.comp {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {P : G → Polynomial ℂ} {F : E → G} {p : E}
    (hP : PolynomialChartFamily P (F p)) (hF : AnalyticAt ℂ F p) :
    PolynomialChartFamily (fun s => P (F s)) p := by
  obtain ⟨n,η,hη,hfactor⟩ := hP
  refine ⟨n,(fun j => η j ∘ F),(fun j => ⟨(hη j).1.comp hF,(hη j).2⟩),?_⟩
  filter_upwards [hF.continuousAt.eventually hfactor] with s hs
  exact hs

lemma node_chart_certificate (f : Flux) :
    ∃ d : AxialParameters, d ≠ 0 ∧ ∀ p : TimePair, (p.1 ≠ 0 ∧ p.2 ≠ 0) →
      axialParameterValue d (axialCoordinates p) ≠ 0 →
      ∃ η : Fin (2*f.q-1) → TimePair → ℂ, Preprint.NodeCharts f p η := by
  let φ : ℕ → ℂ := fun j => omega f^j
  let P := (axialModelPair φ f.q).1
  have hφ : ∀ j, j < f.q → φ j ≠ 0 := fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hc : P.coeff 0 ≠ 0 := by
    simpa only [P,Bool.false_eq_true,ite_false] using
      Preprint.axialModel_constant_ne_zero φ f.q f.q_pos hφ hφ0 false
  obtain ⟨d,hd,hcert⟩ := axial_polynomial_chart_certificate P hc
  refine ⟨d,hd,?_⟩
  intro p hp hvalue
  have hpa : (axialCoordinates p).1 ≠ 0 ∧ (axialCoordinates p).2 ≠ 0 :=
    ⟨mul_ne_zero hp.1 hp.2,div_ne_zero hp.2 hp.1⟩
  have hdval : axialParameterEval (axialCoordinates p) hpa d ≠ 0 := by
    rw [axialParameterEval_eq_value]
    exact hvalue
  have hfamily := (hcert (axialCoordinates p) hpa hdval).comp (axialCoordinates_analytic p hp.1)
  have heq : (fun s => axialPolynomialFamily P (axialCoordinates s)) =ᶠ[𝓝 p]
      (fun s => Preprint.nodePolynomial f s.1 s.2) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
      continuous_snd.continuousAt.eventually_ne hp.2] with s hs1 hs2
    have hs : (axialCoordinates s).1 ≠ 0 ∧ (axialCoordinates s).2 ≠ 0 :=
      ⟨mul_ne_zero hs1 hs2,div_ne_zero hs2 hs1⟩
    rw [axialPolynomialFamily_of_unit P (axialCoordinates s) hs]
    exact (Preprint.axialModelPair_specializes φ f.q (axialCoordinates s) hs).1
  have hf := hfamily.congr heq
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hdeg⟩ := Preprint.axial_degrees φ f.q f.q_pos hφ hφ0
  have hh := hdeg (axialCoordinates p).1 (axialCoordinates p).2 hpa.1 hpa.2
  have hdegree : (Preprint.nodePolynomial f p.1 p.2).natDegree = 2*f.q-1 := hh.1
  have hnonzero : Preprint.nodePolynomial f p.1 p.2 ≠ 0 := by
    intro he
    rw [he,Polynomial.natDegree_zero] at hdegree
    have hq := f.q_pos
    omega
  obtain ⟨η,hη,hfactor⟩ := hf.of_natDegree (2*f.q-1) hdegree hnonzero
  exact ⟨η,hη,hfactor⟩

end HarperSquare.ProveWalk
