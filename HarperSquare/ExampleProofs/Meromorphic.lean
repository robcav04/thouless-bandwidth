import HarperSquare.Reduction
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ExampleProofs

theorem real_punctured (a : ℝ) :
    Tendsto (fun v : ℝ => (v:ℂ)) (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using hv

theorem meromorphic_real_identity (f g : ℂ→ℂ)
    (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ) (a : ℝ)
    (he : (fun v : ℝ => f v)=ᶠ[𝓝 a] (fun v => g v)) :
    ∀ z : ℂ, f=ᶠ[𝓝[≠] z] g := by
  let F : ℂ→ℂ := fun z => f z-g z
  have hF : MeromorphicOn F univ := hf.sub hg
  have hr : ∀ᶠ v : ℝ in 𝓝[≠] a, F v=0 := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with v hv
    exact sub_eq_zero.mpr hv
  have hz : meromorphicOrderAt F (a:ℂ)=⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact ((hF (a:ℂ) (mem_univ _)).frequently_zero_iff_eventuallyEq_zero).mp
      ((real_punctured a).frequently hr.frequently)
  intro z
  have hz' := hF.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ (a:ℂ)) (mem_univ z) hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with u hu
  exact sub_eq_zero.mp hu

theorem meromorphic_real_regular (f : ℂ→ℂ) (g : ℝ→ℂ) (a : ℝ)
    (hf : AnalyticAt ℂ f (a:ℂ) ∨ Tendsto (fun z => ‖f z‖) (𝓝[≠] (a:ℂ)) atTop)
    (hg : ContinuousAt g a) (he : (fun v : ℝ => f v)=ᶠ[𝓝 a] g) :
    AnalyticAt ℂ f (a:ℂ) := by
  rcases hf with hf | hf
  · exact hf
  · exfalso
    have hh : Tendsto (fun v : ℝ => ‖f v‖) (𝓝[≠] a) (𝓝 ‖g a‖) :=
      (hg.tendsto.mono_left nhdsWithin_le_nhds).norm.congr'
        (by filter_upwards [he.filter_mono nhdsWithin_le_nhds] with v hv; exact congrArg norm hv.symm)
    exact not_tendsto_atTop_of_tendsto_nhds hh (hf.comp (real_punctured a))

theorem complex_deriv_real_model (f : ℂ→ℂ) (g : ℝ→ℂ) (a : ℝ) (c : ℂ)
    (hf : AnalyticAt ℂ f (a:ℂ)) (hg : HasDerivAt g c a)
    (he : (fun v : ℝ => f v)=ᶠ[𝓝 a] g) : deriv f (a:ℂ)=c := by
  have hh : HasDerivAt (fun v : ℝ => f v) (deriv f (a:ℂ)) a := by
    convert! hf.differentiableAt.hasDerivAt.comp_ofReal using 1
  exact (hh.congr_of_eventuallyEq he.symm).unique hg

theorem regular_identity (f g : ℂ→ℂ) (z : ℂ)
    (he : f=ᶠ[𝓝[≠] z] g) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : f z=g z := by
  exact tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

def normalizedInverse (f : ℂ→ℂ) : ℂ→ℂ :=
  toMeromorphicNFOn (fun z => (f z)⁻¹) univ

theorem normalizedInverse_meromorphic (f : ℂ→ℂ) : MeromorphicOn (normalizedInverse f) univ :=
  (meromorphicNFOn_toMeromorphicNFOn (fun z => (f z)⁻¹) univ).meromorphicOn

theorem normalizedInverse_normal (f : ℂ→ℂ) (z : ℂ) :
    AnalyticAt ℂ (normalizedInverse f) z ∨
      Tendsto (fun a => ‖normalizedInverse f a‖) (𝓝[≠] z) atTop := by
  have hn := meromorphicNFOn_toMeromorphicNFOn (fun z => (f z)⁻¹) univ (mem_univ z)
  rcases meromorphicNFAt_iff_analyticAt_or.mp hn with h | h
  · exact Or.inl h
  · exact Or.inr (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg h.2.1))

theorem normalizedInverse_regular_value (f : ℂ→ℂ) (hf : MeromorphicOn f univ)
    (z : ℂ) (hz : AnalyticAt ℂ f z) (hne : f z≠0) : normalizedInverse f z=(f z)⁻¹ := by
  have hh : MeromorphicNFAt (fun a => (f a)⁻¹) z := (hz.inv hne).meromorphicNFAt
  have hfi : MeromorphicOn (fun a => (f a)⁻¹) univ := hf.inv
  unfold normalizedInverse toMeromorphicNFOn
  rw [dif_pos hfi]
  dsimp only
  rw [dif_pos (mem_univ z)]
  exact congrArg (fun F : ℂ→ℂ => F z) (toMeromorphicNFAt_eq_self.mpr hh)

theorem normalizedInverse_regular_analytic (f : ℂ→ℂ) (hf : MeromorphicOn f univ)
    (z : ℂ) (hz : AnalyticAt ℂ f z) (hne : f z≠0) :
    AnalyticAt ℂ (normalizedInverse f) z := by
  have he : normalizedInverse f=ᶠ[𝓝 z] (fun a => (f a)⁻¹) := by
    filter_upwards [hz.eventually_analyticAt,hz.continuousAt.eventually_ne hne] with a ha hna
    exact normalizedInverse_regular_value f hf a ha hna
  exact (analyticAt_congr he).mpr (hz.inv hne)

theorem normalizedInverse_recover (f : ℂ→ℂ) (hf : MeromorphicOn f univ)
    (hnormal : ∀ z, AnalyticAt ℂ f z ∨ Tendsto (fun a => ‖f a‖) (𝓝[≠] z) atTop)
    (z : ℂ) (hz : AnalyticAt ℂ (normalizedInverse f) z) (hne : normalizedInverse f z≠0) :
    AnalyticAt ℂ f z ∧ f z=(normalizedInverse f z)⁻¹ := by
  have he : normalizedInverse f=ᶠ[𝓝[≠] z] (fun a => (f a)⁻¹) :=
    hf.inv.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hei : f=ᶠ[𝓝[≠] z] (fun a => (normalizedInverse f a)⁻¹) := by
    filter_upwards [he] with a ha
    rw [ha,inv_inv]
  have han : AnalyticAt ℂ (fun a => (normalizedInverse f a)⁻¹) z := hz.inv hne
  have hfz : AnalyticAt ℂ f z := by
    rcases hnormal z with h | h
    · exact h
    · have hfin := (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hei.symm
      exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfin.norm h)
  exact ⟨hfz,regular_identity _ _ z hei hfz han⟩

theorem model_from_right (f : ℂ→ℂ) (g : ℝ→ℂ) (a : ℝ) (c : ℂ)
    (hnormal : AnalyticAt ℂ f (a:ℂ) ∨ Tendsto (fun z => ‖f z‖) (𝓝[≠] (a:ℂ)) atTop)
    (hg : HasDerivAt g c a)
    (he : (fun v : ℝ => f v)=ᶠ[𝓝[>] a] g) :
    AnalyticAt ℂ f (a:ℂ) ∧ f a=g a ∧ deriv f (a:ℂ)=c := by
  have hpath : Tendsto (fun v : ℝ => (v:ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using ne_of_gt hv
  have hfinite : Tendsto (fun v : ℝ => f v) (𝓝[>] a) (𝓝 (g a)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm
  have han : AnalyticAt ℂ f (a:ℂ) := by
    rcases hnormal with h | h
    · exact h
    · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinite.norm (h.comp hpath))
  have hvalue : f a=g a := tendsto_nhds_unique
    (han.continuousAt.tendsto.comp (hpath.mono_right nhdsWithin_le_nhds)) hfinite
  have hd : HasDerivAt (fun v : ℝ => f v) (deriv f (a:ℂ)) a := by
    convert! han.differentiableAt.hasDerivAt.comp_ofReal using 1
  have hmatch := hd.hasDerivWithinAt.congr_of_eventuallyEq he.symm hvalue.symm
  exact ⟨han,hvalue,(uniqueDiffWithinAt_Ioi a).eq_deriv (Ioi a) hmatch hg.hasDerivWithinAt⟩

theorem normal_form_alternative (f : ℂ→ℂ) (hf : MeromorphicNFOn f univ) (z : ℂ) :
    AnalyticAt ℂ f z ∨ Tendsto (fun a => ‖f a‖) (𝓝[≠] z) atTop := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp (hf (mem_univ z)) with h | h
  · exact Or.inl h
  · exact Or.inr (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg h.2.1))

end HarperSquare.ExampleProofs
