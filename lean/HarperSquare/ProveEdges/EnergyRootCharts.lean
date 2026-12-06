import HarperSquare.ProveEdges.PolynomialResidues
import HarperSquare.LayerProofs.MovingRoot
import HarperSquare.StopProofs.FiniteRoots

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

lemma polynomial_eval_analyticAt (p : ℂ[X]) (a : ℂ) : AnalyticAt ℂ p.eval a := by
  exact (show Differentiable ℂ p.eval from fun w => (p.hasDerivAt w).differentiableAt).analyticAt a

/-- The simple moving energy roots used in Proposition 2.3, Step 1. -/
lemma simple_energy_root_chart (p : ℂ[X]) (z a : ℂ) (ha : p.eval a = 4*z)
    (hd : p.derivative.eval a ≠ 0) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e z ∧ e z = a ∧
      (∀ᶠ t in 𝓝 z, p.eval (e t) = 4*t) ∧ HasDerivAt e (4/p.derivative.eval a) z := by
  let F : ℂ → ℂ := fun w => p.eval w-4*z
  have hF : AnalyticAt ℂ F a := (polynomial_eval_analyticAt p a).sub analyticAt_const
  have h0 : F a = 0 := sub_eq_zero.mpr ha
  have hdF : deriv F a ≠ 0 := by
    rw [show deriv F a = p.derivative.eval a from ((p.hasDerivAt a).sub_const _).deriv]
    exact hd
  obtain ⟨u, hu, hu0, hpu⟩ := LayerProofs.analytic_inverse_at_simple_zero F a hF h0 hdF
  let e : ℂ → ℂ := fun t => u (4*(t-z))
  have he : AnalyticAt ℂ e z := by
    apply hu.comp_of_eq (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    simp
  have he0 : e z = a := by simp [e, hu0]
  have heq : ∀ᶠ t in 𝓝 z, p.eval (e t) = 4*t := by
    have ht : Tendsto (fun t : ℂ => 4*(t-z)) (𝓝 z) (𝓝 0) := by
      have hc : Continuous (fun t : ℂ => 4*(t-z)) := by fun_prop
      simpa using hc.tendsto z
    filter_upwards [ht.eventually hpu] with t ht
    dsimp [F] at ht
    dsimp [e]
    linear_combination ht
  refine ⟨e, he, he0, heq, ?_⟩
  have hchain := (p.hasDerivAt (e z)).comp z he.differentiableAt.hasDerivAt
  have hlinear : HasDerivAt (fun t : ℂ => 4*t) 4 z := by
    simpa using (hasDerivAt_id z).const_mul (4:ℂ)
  have heq' : (fun t => p.eval (e t)) =ᶠ[𝓝 z] (fun t => 4*t) := heq
  have hder := (hchain.congr_of_eventuallyEq heq'.symm).unique hlinear
  rw [he0] at hder
  have heder : deriv e z = 4/p.derivative.eval a :=
    (eq_div_iff hd).mpr (by simpa only [mul_comm] using hder)
  simpa only [heder] using he.differentiableAt.hasDerivAt

lemma complexLevel_chart (f : Flux) (z a : ℂ)
    (ha : a ∈ (complexLevel f z).roots.toFinset)
    (hd : (complexLevel f z).derivative.eval a ≠ 0) :
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e z ∧ e z = a ∧
      (∀ᶠ t in 𝓝 z, (complexLevel f t).eval (e t) = 0) := by
  have h0 : (complexLevel f z).eval a = 0 :=
    (mem_roots (complexLevel_ne_zero f z)).mp (Multiset.mem_toFinset.mp ha)
  have hh := simple_energy_root_chart ((P f).map Complex.ofRealHom) z a
    (sub_eq_zero.mp (by simpa only [complexLevel, eval_sub, eval_C] using h0))
    (by simpa only [complexLevel, derivative_sub, derivative_C, sub_zero] using hd)
  obtain ⟨e, he, he0, heq, _⟩ := hh
  refine ⟨e, he, he0, heq.mono (fun t ht => ?_)⟩
  simpa only [complexLevel, eval_sub, eval_C, ht, sub_self]

end HarperSquare.ProveEdges
