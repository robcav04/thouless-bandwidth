import HarperSquare.ProveFlow.LevelMeromorphic
import HarperSquare.ProveFlow.OrbitNormalization

/-! Proposition 7.2, Step 3: the meromorphic observations of the compact
elapsed-time action satisfy the original equations at every regular point. -/
noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem level_action_torus_deriv (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (G : UniformLocalComplexFlow (ResolvedLevel f x))
    (hG : ∀ j p, p ∈ (levelCharts f x hx.2 j).source →
      (fun t => G.globalAct t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (levelCharts f x hx.2 j).localFlow t p))
    (p : ResolvedLevel f x) (s : ℂ) (hs : (G.globalAct s p).val ∈ torusSource) :
    HasDerivAt (fun t => torusCoord (G.globalAct t p).val)
      (torusVelocity f (torusCoord (G.globalAct s p).val)) s := by
  let q := G.globalAct s p
  have hd := (germ_chart_local_deriv_equiv (torusGermChart f x) pairCoordinates q hs).self_of_nhds
  change HasDerivAt (fun t => torusCoord ((torusGermChart f x).localFlow t q).val)
    (torusVelocity f (torusCoord ((torusGermChart f x).localFlow 0 q).val)) 0 at hd
  rw [germ_chart_local_zero (torusGermChart f x) q hs] at hd
  have he : (fun t => torusCoord (G.globalAct (t+s) p).val) =ᶠ[𝓝 (0:ℂ)]
      (fun t => torusCoord ((torusGermChart f x).localFlow t q).val) := by
    filter_upwards [hG 0 q hs] with t ht
    rw [G.global_add,ht]
    rfl
  have hd' := hd.congr_of_eventuallyEq he
  have hd0 : HasDerivAt (fun t => torusCoord (G.globalAct (t+s) p).val) (torusVelocity f (torusCoord q.val)) (s-s) := by simpa only [sub_self] using hd'
  have hd'' := hd0.comp_sub_const s s
  simpa only [sub_self,sub_add_cancel] using hd''

theorem normalized_level_equation (f : Flux) (x : ℝ) (a : ℂ → ResolvedLevel f x)
    (ha : Continuous a)
    (hD : ∀ s, (a s).val ∈ torusSource → HasDerivAt (fun t => torusCoord (a t).val)
      (torusVelocity f (torusCoord (a s).val)) s)
    (U Z : ℂ → ℂ)
    (hU : ∀ s, U =ᶠ[𝓝[≠] s] (fun t => (torusCoord (a t).val).1))
    (hZ : ∀ s, Z =ᶠ[𝓝[≠] s] (fun t => (torusCoord (a t).val).2))
    (s : ℂ) (hu : U s ≠ 0) (hz : Z s ≠ 0)
    (hau : AnalyticAt ℂ U s) (haz : AnalyticAt ℂ Z s) :
    D f (U s) (Z s) = (4*x:ℂ) ∧
      HasDerivAt (fun t => (U t,Z t)) (torusVelocity f (U s,Z s)) s := by
  have hc : Continuous (fun t => (a t).val) := continuous_subtype_val.comp ha
  have h0 : ContinuousAt (fun t => (a t).val 0) s := (continuous_apply 0 |>.comp hc).continuousAt
  have h1 : ContinuousAt (fun t => (a t).val 1) s := (continuous_apply 1 |>.comp hc).continuousAt
  have he0 := sphere_lift_at_nonzero (fun t => (a t).val 0) U s h0 hau.continuousAt hu (hU s)
  have he1 := sphere_lift_at_nonzero (fun t => (a t).val 1) Z s h1 haz.continuousAt hz (hZ s)
  have hs : (a s).val ∈ torusSource := by
    change (a s).val 0 ≠ ∞ ∧ (a s).val 1 ≠ ∞ ∧ sphereValue ((a s).val 0) ≠ 0 ∧ sphereValue ((a s).val 1) ≠ 0
    rw [he0,he1,sphereValue_coe,sphereValue_coe]
    exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,hu,hz⟩
  have hval : torusCoord (a s).val = (U s,Z s) := by
    change (sphereValue ((a s).val 0),sphereValue ((a s).val 1)) = _
    rw [he0,he1,sphereValue_coe,sphereValue_coe]
  have hd := hD s hs
  have he : (fun t => (U t,Z t)) =ᶠ[𝓝[≠] s] (fun t => torusCoord (a t).val) := by
    filter_upwards [hU s,hZ s] with t ht hz
    exact Prod.ext ht hz
  have hen := (hau.continuousAt.prodMk haz.continuousAt).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd.continuousAt |>.mp he
  refine ⟨?_,?_⟩
  · simpa only [torusHamiltonian,hval] using torus_trace_on_level f x (a s) hs
  · rw [hval] at hd
    exact hd.congr_of_eventuallyEq hen

end HarperSquare.ProveFlow
