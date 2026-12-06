import HarperSquare.ProveWalk.MeromorphicGermBridge
import HarperSquare.ProveWalk.ComplexStrip

/-! Proposition 7.3 Step 2: continue the complete
coordinate germs along the real elapsed-time line, retaining the
normal forms at zeros and poles. This is the real-line restriction
of the same meromorphic continuation used by the complex flow. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma analytic_restrict_real (f : ℂ → ℂ) (x : ℝ) (hf : AnalyticAt ℂ f (x:ℂ)) :
    AnalyticAt ℝ (fun t : ℝ => f (t:ℂ)) x := by
  have hR : AnalyticAt ℝ f (x:ℂ) := hf.restrictScalars
  exact AnalyticAt.comp (f := fun t : ℝ => (t:ℂ)) (g := f) (x := x) hR
    (Complex.ofRealCLM.analyticAt x)

lemma meromorphic_nf_restrict_real (f : ℂ → ℂ) (x : ℝ) (hf : MeromorphicNFAt f (x:ℂ)) :
    MeromorphicNFAt (fun t : ℝ => f (t:ℂ)) x := by
  apply meromorphicNFAt_iff_analyticAt_or.mpr
  rcases meromorphicNFAt_iff_analyticAt_or.mp hf with ha | ⟨hm,ho,hzero⟩
  · exact Or.inl (analytic_restrict_real f x ha)
  · right
    have hmR : MeromorphicAt (fun t : ℝ => f (t:ℂ)) x := by
      simpa only [Function.comp_def] using!
        hm.comp_analyticAt (g := fun t : ℝ => (t:ℂ)) (Complex.ofRealCLM.analyticAt x)
    have htC : Tendsto (fun t : ℂ => ‖f t‖) (𝓝[≠] (x:ℂ)) atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg ho)
    have htR : Tendsto (fun t : ℝ => ‖f (t:ℂ)‖) (𝓝[≠] x) atTop :=
      htC.comp (ofReal_tendsto_punctured x)
    have horder : meromorphicOrderAt (fun t : ℝ => f (t:ℂ)) x < 0 :=
      (tendsto_cobounded_iff_meromorphicOrderAt_neg hmR).mp
        (tendsto_norm_atTop_iff_cobounded.mp htR)
    exact ⟨hmR,horder,hzero⟩

lemma meromorphic_nf_on_restrict_real (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ) :
    MeromorphicNFOn (fun t : ℝ => f (t:ℂ)) univ := by
  intro x _
  exact meromorphic_nf_restrict_real f x (hf (mem_univ (x:ℂ)))

lemma meromorphic_real_nf_eq_of_germ_at (f g : ℝ → ℂ) (hf : MeromorphicNFOn f univ)
    (hg : MeromorphicNFOn g univ) (x : ℝ) (hx : f =ᶠ[𝓝[≠] x] g) : f = g := by
  have hsub : MeromorphicOn (f-g) univ := hf.meromorphicOn.sub hg.meromorphicOn
  have ho : meromorphicOrderAt (f-g) x = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
    (hx.mono (fun _ h => sub_eq_zero.mpr h))
  funext s
  have hs := hsub.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ s) ho
  have he : f =ᶠ[𝓝[≠] s] g := (meromorphicOrderAt_eq_top_iff.mp hs).mono (fun _ h => sub_eq_zero.mp h)
  exact (((hf (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (mem_univ s))).mp he).eq_of_nhds

end HarperSquare.ProveWalk
