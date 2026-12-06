import HarperSquare.Core
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! Generic loci for the rational two-form continuation in Proposition 6.2.
A nonzero polynomial exceptional equation leaves an open dense subset of
the two complex parameters. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

lemma analytic_nonzero_locus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [PreconnectedSpace E] (f : E → ℂ) (hf : AnalyticOnNhd ℂ f univ)
    (hex : ∃ x, f x ≠ 0) : IsOpen {x | f x ≠ 0} ∧ Dense {x | f x ≠ 0} := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x (mem_univ x)).continuousAt)
  refine ⟨(isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage hc, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra h
  obtain ⟨x,hx⟩ := hUne
  have hz : ∀ s ∈ U, f s = 0 := by
    intro s hs
    by_contra hfs
    exact h ⟨s,hs,hfs⟩
  have hUevent : ∀ᶠ s in 𝓝 x, s ∈ U := hU.mem_nhds hx
  have he : f =ᶠ[𝓝 x] (0 : E → ℂ) := hUevent.mono (fun s hs => hz s hs)
  have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x) he
  obtain ⟨y,hy⟩ := hex
  exact hy (hall (mem_univ y))

lemma polynomial_pair_nonzero_locus (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    IsOpen {s : ℂ × ℂ | MvPolynomial.eval ![s.1,s.2] P ≠ 0} ∧
      Dense {s : ℂ × ℂ | MvPolynomial.eval ![s.1,s.2] P ≠ 0} := by
  have hA : AnalyticOnNhd ℂ (fun s : ℂ × ℂ => MvPolynomial.eval ![s.1,s.2] P) univ := by
    intro s _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun p : ℂ × ℂ => ![p.1,p.2] i) s := by
      intro i
      fin_cases i
      · exact analyticAt_fst
      · exact analyticAt_snd
    simpa only [MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hc P
  have hex : ∃ v : Fin 2 → ℂ, MvPolynomial.eval v P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro v
    simpa only [map_zero] using h v
  obtain ⟨v,hv⟩ := hex
  apply analytic_nonzero_locus _ hA
  refine ⟨(v 0,v 1), ?_⟩
  have hc : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [hc]
  exact hv

end HarperSquare.ProveWalk
