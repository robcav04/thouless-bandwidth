import HarperSquare.ProveFlow.GermCharts

noncomputable section
open Set Filter Metric
open scoped Topology
namespace HarperSquare.ProveFlow
variable {X : Type*} [TopologicalSpace X]

theorem germ_chart_local_zero (C : GermChart X) (p : X) (hp : p ∈ C.source) : C.localFlow 0 p = p :=
  (C.local_spec p hp).choose_spec.2.2.1

theorem germ_chart_local_stay (C : GermChart X) (p : X) (hp : p ∈ C.source) :
    ∀ᶠ t in 𝓝 (0:ℂ), C.localFlow t p ∈ C.source := by
  obtain ⟨ε,hε,hstay,_,_,_⟩ := C.local_spec p hp
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with t ht
  exact hstay t (by simpa only [mem_ball,dist_eq_norm,sub_zero] using ht)

theorem germ_chart_local_deriv (C : GermChart X) (p : X) (hp : p ∈ C.source) :
    ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => C.coord (C.localFlow s p))
      (C.field (C.coord (C.localFlow t p))) t := by
  obtain ⟨ε,hε,_,_,hD,_⟩ := C.local_spec p hp
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with t ht
  exact hD t (by simpa only [mem_ball,dist_eq_norm,sub_zero] using ht)

theorem germ_chart_local_continuousAt (C : GermChart X) (p : X) (hp : p ∈ C.source) :
    ContinuousAt (fun t => C.localFlow t p) 0 := by
  let Y := range (fun q : C.source => C.coord q)
  have hstay := germ_chart_local_stay C p hp
  have hz := germ_chart_local_zero C p hp
  have hcoord := (germ_chart_local_deriv C p hp).self_of_nhds.continuousAt
  have hlim : Tendsto (fun t => C.coord (C.localFlow t p)) (𝓝 (0:ℂ)) (𝓝[Y] (C.coord p)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [hz] using hcoord.tendsto
    · filter_upwards [hstay] with t ht
      exact ⟨⟨C.localFlow t p,ht⟩,rfl⟩
  have hinv : ContinuousWithinAt (germ_chart_inverse C p) Y (C.coord p) :=
    germ_chart_inverse_continuous C p (C.coord p) ⟨⟨p,hp⟩,rfl⟩
  have ht := hinv.tendsto.comp hlim
  rw [germ_chart_coord_inverse C p p hp] at ht
  have heq : (fun t => germ_chart_inverse C p (C.coord (C.localFlow t p))) =ᶠ[𝓝 (0:ℂ)]
      (fun t => C.localFlow t p) := by
    filter_upwards [hstay] with t ht
    exact germ_chart_coord_inverse C p _ ht
  have ht' : Tendsto (fun t => C.localFlow t p) (𝓝 (0:ℂ)) (𝓝 p) := by
    apply ht.congr'
    simpa only [Function.comp_def] using heq
  simpa only [ContinuousAt,hz] using ht'

theorem germ_chart_local_deriv_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : GermChart X) (e : (Fin C.dim → ℂ) ≃L[ℂ] E) (p : X) (hp : p ∈ C.source) :
    ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => e (C.coord (C.localFlow s p)))
      (e (C.field (C.coord (C.localFlow t p)))) t := by
  filter_upwards [germ_chart_local_deriv C p hp] with t ht
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht

theorem germ_chart_local_unique (C : GermChart X) (p : X) (hp : p ∈ C.source)
    (f : ℂ → X) (hf0 : f 0 = p) (hstay : ∀ᶠ t in 𝓝 (0:ℂ), f t ∈ C.source)
    (hD : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => C.coord (f s)) (C.field (C.coord (f t))) t) :
    f =ᶠ[𝓝 (0:ℂ)] (fun t => C.localFlow t p) := by
  have hz := germ_chart_local_zero C p hp
  have hV : AnalyticAt ℂ C.field (C.coord (f 0)) := by
    rw [hf0]
    exact C.holomorphic _ (C.image ⟨p,hp,rfl⟩)
  have he := local_complex_ode_unique C.field (fun t => C.coord (f t))
    (fun t => C.coord (C.localFlow t p)) hV hD (germ_chart_local_deriv C p hp) (by rw [hf0,hz])
  filter_upwards [he,hstay,germ_chart_local_stay C p hp] with t ht hf hg
  exact congrArg Subtype.val (C.embedding.injective
    (show (fun p : C.source => C.coord p) ⟨f t,hf⟩ =
      (fun p : C.source => C.coord p) ⟨C.localFlow t p,hg⟩ from ht))

end HarperSquare.ProveFlow
