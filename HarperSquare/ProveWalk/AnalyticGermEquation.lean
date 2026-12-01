import HarperSquare.ProveWalk.FlowAnalytic

/-! Proposition 7.3 Step 1: at an analytic affine initial
state the punctured elapsed-time equations extend to an ordinary local
holomorphic solution. This lets real-flow uniqueness fix the reflection. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma analytic_level_germ_equation {f : Flux} {x : ℝ} (germ : Preprint.LevelGerm f x)
    (hua : AnalyticAt ℂ germ.u 0) (hza : AnalyticAt ℂ germ.z 0)
    (hu : germ.u 0 ≠ 0) (hz : germ.z 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => (germ.u s,germ.z s))
      (Preprint.flowVelocity f (germ.u t,germ.z t)) t := by
  have hpair : AnalyticAt ℂ (fun t => (germ.u t,germ.z t)) 0 := hua.prod hza
  have hV : AnalyticAt ℂ (fun t => Preprint.flowVelocity f (germ.u t,germ.z t)) 0 :=
    AnalyticAt.comp (f := fun t => (germ.u t,germ.z t)) (g := Preprint.flowVelocity f) (x := 0)
      (flowVelocity_analytic f (germ.u 0,germ.z 0) ⟨hu,hz⟩) hpair
  have hVU : AnalyticAt ℂ (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).1) 0 := analyticAt_fst.comp hV
  have hVZ : AnalyticAt ℂ (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).2) 0 := analyticAt_snd.comp hV
  have heU : deriv germ.u =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).1) := by
    filter_upwards [germ.regular] with t ht
    exact ht.2.2.2.2.2.1.deriv
  have heZ : deriv germ.z =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).2) := by
    filter_upwards [germ.regular] with t ht
    exact ht.2.2.2.2.2.2.deriv
  have hEU : deriv germ.u =ᶠ[𝓝 (0:ℂ)] (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).1) :=
    (hua.deriv.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hVU.meromorphicNFAt).mp heU
  have hEZ : deriv germ.z =ᶠ[𝓝 (0:ℂ)] (fun t => (Preprint.flowVelocity f (germ.u t,germ.z t)).2) :=
    (hza.deriv.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hVZ.meromorphicNFAt).mp heZ
  filter_upwards [hua.eventually_analyticAt,hza.eventually_analyticAt,hEU,hEZ] with t htu htz htU htZ
  have hdu := htu.differentiableAt.hasDerivAt
  have hdz := htz.differentiableAt.hasDerivAt
  rw [htU] at hdu
  rw [htZ] at hdz
  exact hdu.prodMk hdz

end HarperSquare.ProveWalk
