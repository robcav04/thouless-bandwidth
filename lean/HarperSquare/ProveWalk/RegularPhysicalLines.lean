import HarperSquare.ProveWalk.UnitPhysicalLines
import HarperSquare.ProveWalk.ComplexGerms

/-! Proposition 7.3 Steps 2--3: a physical horizontal
line contains affine running states. Isolated zeros and dense torus
charts allow the same horizontal line to avoid both stops. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma complete_multiplier_eventually_ne {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (s c : ℂ) (ha : AnalyticAt ℂ Γ.w s) : ∀ᶠ t in 𝓝[≠] s, Γ.w t ≠ c := by
  rcases ha.eventually_eq_or_eventually_ne analyticAt_const with he | hne
  · have hEq := meromorphic_nf_eq_of_germ_at Γ.w (fun _ => c) Γ.w_meromorphic
      (fun {_} _ => analyticAt_const.meromorphicNFAt) s (he.filter_mono nhdsWithin_le_nhds)
    exact False.elim (Γ.nonconstant ⟨c,fun t => congrFun hEq t⟩)
  · exact hne

lemma physical_line_regular_point {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (s : ℂ) (hs : ‖Γ.w s‖ = 1) :
    ∃ r : ℝ, RegularUnitTime Γ (s+r) := by
  have hws : Γ.w s ≠ 0 := by intro he; rw [he,norm_zero] at hs; norm_num at hs
  have hwa := meromorphic_nf_analytic_of_ne_zero Γ.w s (Γ.w_meromorphic (mem_univ s)) hws
  have htrans : Tendsto (fun t : ℂ => s+t) (𝓝[≠] (0:ℂ)) (𝓝[≠] s) := by
    simpa only [id_eq,add_zero] using ((hasDerivAt_id (0:ℂ)).const_add s).tendsto_nhdsNE (by norm_num)
  have hreal : Tendsto (fun r : ℝ => s+(r:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] s) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using htrans.comp (ofReal_tendsto_punctured 0)
  obtain ⟨r,hr⟩ := (hreal.eventually ((Γ.torus_dense s).and
    ((complete_multiplier_eventually_ne Γ s 1 hwa).and (complete_multiplier_eventually_ne Γ s (-1) hwa)))).exists
  exact ⟨r,unit_time_physical_line C Γ hx s hs r,hr.2.1,hr.2.2,hr.1⟩

end HarperSquare.ProveWalk
