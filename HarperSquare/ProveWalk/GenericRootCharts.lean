import HarperSquare.ProveWalk.LocalizedPolynomials
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Generic analytic root charts with multiplicity, as used in
Proposition 6.2. Unique factorization reduces to separable nonconstant
factors; multiplying chart families retains every repeated factor. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

lemma irreducible_axial_chart_locus (P : Polynomial AxialParameters) (hP : Irreducible P)
    (hConst : P.coeff 0 ≠ 0) :
    ∃ d : AxialParameters, d ≠ 0 ∧ ∀ (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0),
      axialParameterEval p hp d ≠ 0 → PolynomialChartFamily (axialPolynomialFamily P) p := by
  by_cases hdeg : P.natDegree = 0
  · refine ⟨1,one_ne_zero,?_⟩
    intro p hp _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    exact axialPolynomialFamily_C_charts _ p hp
  · obtain ⟨A,B,c,hc,hcert⟩ := irreducible_separability_certificate P hP hdeg
    refine ⟨P.leadingCoeff*P.coeff 0*c,
      mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP.ne_zero) hConst) hc,?_⟩
    intro p hp hd
    have hv : (axialParameterEval p hp P.leadingCoeff ≠ 0 ∧
        axialParameterEval p hp (P.coeff 0) ≠ 0) ∧ axialParameterEval p hp c ≠ 0 := by
      simpa only [map_mul,mul_ne_zero_iff] using hd
    have hsep : (axialPolynomialFamily P p).Separable := by
      rw [axialPolynomialFamily_of_unit P p hp]
      exact separable_of_certificate (axialParameterEval p hp) P A B c hcert hv.2
    have hzero : (axialPolynomialFamily P p).eval 0 ≠ 0 := by
      rw [axialPolynomialFamily_of_unit P p hp,← coeff_zero_eq_eval_zero,coeff_map]
      exact hv.1.2
    obtain ⟨η,hη,hfactor⟩ := analytic_charts_of_separable P.natDegree
      (axialPolynomialFamily P) p hsep hzero (axialPolynomialFamily_eval_analytic P p hp)
      (axialPolynomialFamily_degree_eventually P p hp hv.1.1)
    exact ⟨P.natDegree,η,hη,hfactor⟩

lemma axial_polynomial_chart_certificate (P : Polynomial AxialParameters) (hConst : P.coeff 0 ≠ 0) :
    ∃ d : AxialParameters, d ≠ 0 ∧ ∀ (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0),
      axialParameterEval p hp d ≠ 0 → PolynomialChartFamily (axialPolynomialFamily P) p := by
  revert hConst
  refine WfDvdMonoid.induction_on_irreducible P ?_ ?_ ?_
  · intro h
    exact False.elim (h (by simp))
  · intro P hUnit _
    refine ⟨1,one_ne_zero,?_⟩
    intro p hp _
    rw [Polynomial.eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hUnit)]
    exact axialPolynomialFamily_C_charts _ p hp
  · intro Q I hQ0 hI ih hConst
    have hmul : I.coeff 0*Q.coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero,eval_mul] using hConst
    obtain ⟨dI,hdI,hcI⟩ := irreducible_axial_chart_locus I hI (left_ne_zero_of_mul hmul)
    obtain ⟨dQ,hdQ,hcQ⟩ := ih (right_ne_zero_of_mul hmul)
    refine ⟨dI*dQ,mul_ne_zero hdI hdQ,?_⟩
    intro p hp hd
    have hv : axialParameterEval p hp dI ≠ 0 ∧ axialParameterEval p hp dQ ≠ 0 := by
      simpa only [map_mul,mul_ne_zero_iff] using hd
    apply ((hcI p hp hv.1).mul (hcQ p hp hv.2)).congr
    exact Filter.Eventually.of_forall (fun s =>
      (congrFun (axialPolynomialFamily_mul I Q) s).symm)

/-- A single nonzero exceptional coefficient controls a dense open locus
where all roots of the polynomial have analytic charts, with multiplicity. -/
lemma axial_polynomial_generic_charts (P : Polynomial AxialParameters) (hConst : P.coeff 0 ≠ 0) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ Dense U ∧
      ∀ p ∈ U, (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ PolynomialChartFamily (axialPolynomialFamily P) p := by
  obtain ⟨d,hd,hcharts⟩ := axial_polynomial_chart_certificate P hConst
  let U := {p : ℂ × ℂ | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ axialParameterValue d p ≠ 0}
  have hU := axialParameter_nonzero_locus d hd
  refine ⟨U,hU.1,hU.2,?_⟩
  intro p hp
  refine ⟨hp.1,hcharts p hp.1 ?_⟩
  rw [axialParameterEval_eq_value]
  exact hp.2

/-- A finite collection of intermediate polynomials shares one dense open
chart locus. The product of the individual certificates controls all of them. -/
lemma axial_polynomials_generic_charts {ι : Type*} [Fintype ι]
    (P : ι → Polynomial AxialParameters) (hConst : ∀ i, (P i).coeff 0 ≠ 0) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
      (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ ∀ i, PolynomialChartFamily (axialPolynomialFamily (P i)) p := by
  classical
  choose d hd hcharts using (fun i => axial_polynomial_chart_certificate (P i) (hConst i))
  let D : AxialParameters := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  let U := {p : ℂ × ℂ | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ axialParameterValue D p ≠ 0}
  have hU := axialParameter_nonzero_locus D hD
  refine ⟨U,hU.1,hU.2,?_⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  intro i
  apply hcharts i p hp.1
  have he : axialParameterEval p hp.1 D ≠ 0 := by
    rw [axialParameterEval_eq_value]
    exact hp.2
  have hv : (∏ j, axialParameterEval p hp.1 (d j)) ≠ 0 := by
    simpa only [D,map_prod] using he
  exact (Finset.prod_ne_zero_iff.mp hv) i (Finset.mem_univ i)

end HarperSquare.ProveWalk
