import HarperSquare.PreprintFlow

/-! Proposition 7.2 applied to a moving affine initial point. This wrapper
retains the ordinary initial values after the meromorphic normalization. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set Metric
open scoped Topology
namespace HarperSquare.PoissonSteps
open ProveFlow Preprint

theorem complete_affine_orbit (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hlevel : D f p.1 p.2 = (4*x:ℂ))
    (hmove : (flowVelocity f p).2 ≠ 0) :
    ∃ Γ : CompleteLevelOrbit f x, AnalyticAt ℂ Γ.u 0 ∧ AnalyticAt ℂ Γ.z 0 ∧
      Γ.u 0 = p.1 ∧ Γ.z 0 = p.2 := by
  let P : ResolvedLevel f x := torusState f x ⟨p,hp.1,hp.2,hlevel⟩
  have hP : P.val ∈ torusSource := torusReconstruct_source f p hp
  obtain ⟨a,ha0,ha⟩ := torus_local_solution f x P hP
  let γ : ℂ → ℂ × ℂ := fun t => torusCoord (a t).val
  have hγ0 : γ 0 = p := by simp only [γ,ha0]; rfl
  have hγa : AnalyticAt ℂ γ 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (ha.mono fun _ ht => ht.2.differentiableAt)
  have hu : AnalyticAt ℂ (fun t => (γ t).1) 0 := analyticAt_fst.comp hγa
  have hz : AnalyticAt ℂ (fun t => (γ t).2) 0 := analyticAt_snd.comp hγa
  have hγd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt γ (flowVelocity f (γ t)) t := by
    filter_upwards [ha] with t ht
    have ht' := torusCoord_mem (a t).val ht.1
    simpa only [flowVelocity,torusVelocity_eq f _ _ ht'.1 ht'.2] using ht.2
  have hd0 : HasDerivAt (fun t => (γ t).2) (flowVelocity f p).2 0 := by
    simpa only [hγ0,Function.comp_def] using!
      (hasFDerivAt_snd (𝕜 := ℂ) (p := γ 0)).comp_hasDerivAt 0 hγd.self_of_nhds
  let germ : LevelGerm f x := {
    u := fun t => (γ t).1
    z := fun t => (γ t).2
    u_meromorphic := hu.meromorphicAt
    z_meromorphic := hz.meromorphicAt
    regular := by
      filter_upwards [ha.filter_mono nhdsWithin_le_nhds,
        hγa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
        hγd.filter_mono nhdsWithin_le_nhds] with t ht hta htd
      have ht' := torusCoord_mem (a t).val ht.1
      refine ⟨ht'.1,ht'.2,analyticAt_fst.comp hta,analyticAt_snd.comp hta,
        torus_trace_on_level f x (a t) ht.1,?_,?_⟩
      · exact (hasFDerivAt_fst (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t htd
      · exact (hasFDerivAt_snd (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t htd
    moving := by
      rintro ⟨b,c,he⟩
      obtain ⟨t,ht,hne⟩ := (he.and (hd0.eventually_ne hmove (c := c))).exists
      exact hne (congrArg Prod.snd ht) }
  obtain ⟨Γ,hΓu,hΓz⟩ := complete_level_flow f x hx germ
  have heu : Γ.u =ᶠ[𝓝 (0:ℂ)] germ.u :=
    ((Γ.u_meromorphic (mem_univ _)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hu.meromorphicNFAt).mp hΓu
  have hez : Γ.z =ᶠ[𝓝 (0:ℂ)] germ.z :=
    ((Γ.z_meromorphic (mem_univ _)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hz.meromorphicNFAt).mp hΓz
  exact ⟨Γ,hu.congr heu.symm,hz.congr hez.symm,
    heu.eq_of_nhds.trans (congrArg Prod.fst hγ0),hez.eq_of_nhds.trans (congrArg Prod.snd hγ0)⟩

end HarperSquare.PoissonSteps
