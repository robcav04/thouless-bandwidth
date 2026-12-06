import HarperSquare.ProveCircuit.NodeAxial
import HarperSquare.ProveCircuit.NodeFactorization
import HarperSquare.ProveCircuit.Nodes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

lemma rationalFilter_torus : ∀ᶠ p : Point in rationalFilter, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have hCX : (C X : Bivar) ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  refine ⟨C X*X,mul_ne_zero hCX Polynomial.X_ne_zero,?_⟩
  intro p hp
  change bivarEval p (C X*X) ≠ 0 at hp
  change p.1 ≠ 0 ∧ p.2 ≠ 0
  have he : p.1*p.2 ≠ 0 := by simp only [bivarEval,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.coe_evalRingHom,
    Polynomial.eval_X,Polynomial.eval₂_X] at hp; exact hp
  exact mul_ne_zero_iff.mp he

/-- The printed degree induction, including its nonzero constant term. -/
lemma node_polynomial_data (f : Flux) (p : Point) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (nodePolynomial f p.1 p.2).natDegree = 2*f.q-1 ∧
    nodePolynomial f p.1 p.2 ≠ 0 ∧ (nodePolynomial f p.1 p.2).eval 0 ≠ 0 := by
  have hω : omega f ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨cm,cp,c0,hcm,hcp,hc0,hform⟩ := axial_degrees (fun n => omega f^n) f.q
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt f.q_pos))
    (fun n _ => pow_ne_zero n hω) (by simp)
  obtain ⟨hdm,hdp,hlm,hlp,h0p,h0m,hformula⟩ := hform (p.1*p.2) (p.2/p.1)
    (mul_ne_zero hp.1 hp.2) (div_ne_zero hp.2 hp.1)
  change (nodePolynomial f p.1 p.2).natDegree = 2*f.q-1 at hdm
  change (nodePolynomial f p.1 p.2).leadingCoeff = cm at hlm
  change (nodePolynomial f p.1 p.2).eval 0 = (p.1*p.2)*c0 at h0m
  refine ⟨hdm,Polynomial.leadingCoeff_ne_zero.mp (by rw [hlm]; exact hcm),?_⟩
  rw [h0m]
  exact mul_ne_zero (mul_ne_zero hp.1 hp.2) hc0

lemma rationalNodePolynomial_ne_zero (f : Flux) : rationalNodePolynomial f ≠ 0 := by
  obtain ⟨p,he,hpt⟩ := ((rationalNodePolynomial_specialize f).and rationalFilter_torus).exists
  intro hz
  apply (node_polynomial_data f p hpt).2.1
  rw [← he,hz,specialize_zero]

lemma rationalNodePolynomial_degree (f : Flux) :
    (rationalNodePolynomial f).natDegree = 2*f.q-1 := by
  obtain ⟨p,hd,he,hpt⟩ := ((specialize_degree _ (rationalNodePolynomial_ne_zero f)).and
    ((rationalNodePolynomial_specialize f).and rationalFilter_torus)).exists
  rw [← hd.1,he]
  exact (node_polynomial_data f p hpt).1

/-- Proposition 6.2: separate square-free
factors of the rational axial polynomial; discard their finitely many
coefficient/Bezout denominator zero sets; apply the complex implicit-function
theorem to every simple factor root, retaining repeated factors. The
nonzero constant term excludes η=0, and Proposition 6.1 gives analytic
square-root choices of the surviving wrap. -/
theorem node_generic (f : Flux) :
    ∃ U : Set Pair, IsOpen U ∧ Dense U ∧
      U ⊆ {p | p.1 ≠ 0 ∧ p.2 ≠ 0} ∧
      ∀ p ∈ U, ∃ η : Fin (2*f.q-1) → Pair → ℂ, NodeCharts f p η ∧
        ∃ a b : Fin (2*f.q-1) → Pair → ℂ,
          ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
            a j p ≠ 0 ∧ b j p ≠ 0 ∧
            (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
              b j s/a j s = axialGain f s.1 s.2 (η j s)) := by
  classical
  have hcharts := rational_polynomial_charts _ (rationalNodePolynomial_ne_zero f)
  rw [rationalNodePolynomial_degree f] at hcharts
  obtain ⟨U,hUo,hUd,hU⟩ := hcharts
  obtain ⟨V,hVo,hVd,hV⟩ := rationalFilter_open_dense
    ((rationalNodePolynomial_specialize f).and rationalFilter_torus)
  refine ⟨U ∩ V,hUo.inter hVo,hUd.inter_of_isOpen_right hVd hVo,?_,?_⟩
  · intro p hp
    exact (hV p hp.2).2
  · intro p hp
    obtain ⟨η,hηa,hηp⟩ := hU p hp.1
    have hpt : p.1 ≠ 0 ∧ p.2 ≠ 0 := (hV p hp.2).2
    have hpoly : ∀ᶠ s in 𝓝 p, nodePolynomial f s.1 s.2 =
        C (nodePolynomial f s.1 s.2).leadingCoeff * ∏ j,(X-C (η j s)) := by
      filter_upwards [hVo.mem_nhds hp.2,hηp] with s hs he
      rw [(hV s hs).1] at he
      exact he
    have hη0 (j : Fin (2*f.q-1)) : η j p ≠ 0 := by
      intro hz
      have he := congrArg (fun Q : Polynomial ℂ => Q.eval 0) hpoly.self_of_nhds
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod] at he
      have hzero : (∏ k : Fin (2*f.q-1), (X-C (η k p) : Polynomial ℂ).eval 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hz]
      rw [hzero,mul_zero] at he
      exact (node_polynomial_data f p hpt).2.2 he
    have hnode : NodeCharts f p η := ⟨fun j => ⟨hηa j,hη0 j⟩,hpoly⟩
    exact ⟨η,hnode,node_wrap_charts f p hpt η hnode⟩

end HarperSquare.ProveCircuit
