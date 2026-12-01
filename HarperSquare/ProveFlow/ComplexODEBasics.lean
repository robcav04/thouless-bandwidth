import HarperSquare.ProveFlow.MeromorphicOrbit
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local uniqueness and relative closed-set preservation in the uniform
ambient chart construction of Lemma 6.4(i). -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem local_complex_ode_unique (V : E → E) (f g : ℂ → E)
    (hV : AnalyticAt ℂ V (f 0))
    (hf : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt f (V (f t)) t)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt g (V (g t)) t)
    (heq : f 0 = g 0) : f =ᶠ[𝓝 (0:ℂ)] g := by
  have hfc : AnalyticAt ℂ f 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hf.mono fun _ h => h.differentiableAt)
  have hgc : AnalyticAt ℂ g 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hg.mono fun _ h => h.differentiableAt)
  have hfr : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f s) (V (f t)) t := by
    have hh : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := (0:ℝ))
    filter_upwards [hh.eventually hf] with t ht
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using
      ht.scomp t Complex.ofRealCLM.hasDerivAt
  have hgr : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => g s) (V (g t)) t := by
    have hh : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := (0:ℝ))
    filter_upwards [hh.eventually hg] with t ht
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using
      ht.scomp t Complex.ofRealCLM.hasDerivAt
  have he := local_real_ode_unique V (fun t : ℝ => f t) (fun t : ℝ => g t) 0
    (by simpa using hV) hfr hgr (by simpa using heq)
  apply (hfc.frequently_eq_iff_eventually_eq hgc).mp
  exact (real_punctured_tendsto 0).frequently
    (he.filter_mono nhdsWithin_le_nhds).frequently

/-- Relative closedness is enough because the ambient solution stays in the
chosen coordinate neighbourhood. -/
theorem relatively_closed_set_ode_invariant
    (V : E → E) (K U : Set E) (hK : closure K ∩ U ⊆ K)
    (hlocal : ∀ p ∈ K, p ∈ U → ∃ c : ℝ → E, c 0 = p ∧
      ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K ∧ HasDerivAt c (V (c t)) t)
    (y : ℝ → E) (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I)
    (hy : ∀ t ∈ I, HasDerivAt y (V (y t)) t)
    (hV : ∀ t ∈ I, AnalyticAt ℂ V (y t)) (hyU : ∀ t ∈ I, y t ∈ U)
    (s : ℝ) (hs : s ∈ I) (hys : y s ∈ K) : ∀ t ∈ I, y t ∈ K := by
  let T : Set ℝ := {t | t ∈ I ∧ y t ∈ K}
  have hopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨c,hc0,hc⟩ := hlocal (y t) ht.2 (hyU t ht.1)
    have hshift (r : ℝ) (hr : r+t ∈ I) :
        HasDerivAt (fun a : ℝ => y (a+t)) (V (y (r+t))) r := by
      simpa only [id_eq,one_smul,Function.comp_def] using (hy (r+t) hr).scomp
        (h := fun a : ℝ => a+t) r ((hasDerivAt_id r).add_const t)
    have hnear : ∀ᶠ r in 𝓝 (0:ℝ), r+t ∈ I := by
      exact ((continuous_id.add continuous_const).continuousAt.tendsto.eventually
        (by simpa using hI.mem_nhds ht.1))
    have huniq := local_real_ode_unique V (fun r => y (r+t)) c 0
      (by simpa using hV t ht.1) (hnear.mono fun r hr => hshift r hr)
      (hc.mono fun r hr => hr.2) (by simpa using hc0.symm)
    have hmem : ∀ᶠ r in 𝓝 (0:ℝ), y (r+t) ∈ K := by
      filter_upwards [huniq,hc] with r hr hc
      rw [hr]
      exact hc.1
    have hsub : Tendsto (fun r : ℝ => r-t) (𝓝 t) (𝓝 (0:ℝ)) := by
      simpa using (show Continuous (fun r : ℝ => r-t) from continuous_id.sub continuous_const).continuousAt.tendsto (x := t)
    filter_upwards [hI.mem_nhds ht.1,hsub.eventually hmem] with r hr hkr
    exact ⟨hr,by simpa using hkr⟩
  have hclosure : closure T ∩ I ⊆ T := by
    intro t ht
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp ht.1
    refine ⟨ht.2,hK ⟨?_,hyU t ht.2⟩⟩
    exact isClosed_closure.mem_of_tendsto ((hy t ht.2).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => subset_closure (hu n).2)
  have hnonempty : (I ∩ T).Nonempty := ⟨s,hs,hs,hys⟩
  have hall := hIc.subset_of_closure_inter_subset hopen hnonempty hclosure
  intro t ht
  exact (hall ht).2

end HarperSquare.ProveFlow


