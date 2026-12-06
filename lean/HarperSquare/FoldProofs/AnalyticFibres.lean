import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem analytic_finite_zeros (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (hn : ∃ x, f x ≠ 0) (K : Set ℝ) (hK : IsCompact K) :
    {x ∈ K | f x=0}.Finite := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz|hz
  · obtain ⟨x,hx⟩ := hn
    exact False.elim (hx (hz (mem_univ x)))
  · have hcod : {x | f x ≠ 0} ∈ codiscreteWithin K :=
      (codiscreteWithin_mono (subset_univ K)) hz
    change (K ∩ {x | f x=0}).Finite
    simpa only [sdiff_eq,compl_setOf,not_not] using hK.finite_sdiff_of_mem_codiscreteWithin hcod

theorem analytic_finite_fibre (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (hn : ¬ ∃ c : ℝ, ∀ x, f x=c) (K : Set ℝ) (hK : IsCompact K) (s : ℝ) :
    {x ∈ K | f x=s}.Finite := by
  have hne : ∃ x, f x-s ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn ⟨s,fun x => sub_eq_zero.mp (h x)⟩
  simpa only [sub_eq_zero] using analytic_finite_zeros (fun x => f x-s)
    (hf.sub analyticOnNhd_const) hne K hK

theorem analytic_inverse_chart (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f univ)
    (x E : ℝ) (hE : f E=x) (hd : deriv f E ≠ 0) :
    ∃ (e : ℝ → ℝ) (U : Set ℝ), e x=E ∧ AnalyticAt ℝ e x ∧
      (f ∘ e) =ᶠ[𝓝 x] id ∧ IsOpen U ∧ E ∈ U ∧ ∀ z ∈ U, e (f z)=z := by
  have ha := hf E (mem_univ E)
  let inv := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ z in 𝓝 E, inv (f z)=z := ha.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨U,hU,hUo,hEU⟩ := eventually_nhds_iff.mp hl
  have hai : AnalyticAt ℝ inv x := by
    rw [← hE]
    exact ha.analyticAt_localInverse hd
  have hr : (f ∘ inv) =ᶠ[𝓝 x] id := by
    rw [← hE]
    exact ha.hasStrictDerivAt.eventually_right_inverse hd
  exact ⟨inv,U,by rw [← hE]; exact hl.self_of_nhds,hai,hr,hUo,hEU,hU⟩

end HarperSquare.FoldProofs
