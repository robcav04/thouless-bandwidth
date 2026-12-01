import HarperSquare.ProveWalk.ScalarPrimitive
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Lemma 6.4(i): shrink the scalar time coordinate so
its holomorphic dual-time and inverse-velocity identities hold at
every point of the chart, not just at its centre. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

lemma scalar_time_chart_neighborhood (V : ℂ → ℂ) (z : ℂ)
    (hV : AnalyticAt ℂ V z) (hV0 : V z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
      (∀ w ∈ e.source, AnalyticAt ℂ V w ∧ V w ≠ 0 ∧ AnalyticAt ℂ e w ∧
        HasDerivAt e ((V w)⁻¹) w) ∧
      ∀ t ∈ e.target, HasDerivAt e.symm (V (e.symm t)) t := by
  obtain ⟨e,hz,he0,hde,hi⟩ := scalar_time_homeomorph V z hV hV0
  have hAe : AnalyticAt ℂ e z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hde.mono (fun _ h => h.differentiableAt))
  have hnear : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ V w ∧ V w ≠ 0 ∧ AnalyticAt ℂ e w ∧
      HasDerivAt e ((V w)⁻¹) w := by
    filter_upwards [hV.eventually_analyticAt,hV.continuousAt.eventually_ne hV0,
      hAe.eventually_analyticAt,hde] with w hw hn ha hd
    exact ⟨hw,hn,ha,hd⟩
  obtain ⟨W,hWsub,hW,hzW⟩ := mem_nhds_iff.mp hnear
  let e' := e.restrOpen W hW
  have hsource : ∀ w ∈ e'.source, AnalyticAt ℂ V w ∧ V w ≠ 0 ∧ AnalyticAt ℂ e' w ∧
      HasDerivAt e' ((V w)⁻¹) w := by
    intro w hw
    exact hWsub hw.2
  refine ⟨e',⟨hz,hzW⟩,he0,hsource,?_⟩
  intro t ht
  let w := e'.symm t
  have hw : w ∈ e'.source := e'.map_target ht
  obtain ⟨hVw,hVw0,hAw,hdw⟩ := hsource w hw
  have hstrict : HasStrictDerivAt e' ((V w)⁻¹) w := by
    rw [← hdw.deriv]
    exact hAw.hasStrictDerivAt
  have hleft : ∀ᶠ a in 𝓝 w, e'.symm (e' a) = a := by
    filter_upwards [e'.open_source.mem_nhds hw] with a ha
    exact e'.left_inv ha
  have hInv := hstrict.to_local_left_inverse (inv_ne_zero hVw0) hleft
  have hright : e' w = t := e'.right_inv ht
  simpa only [inv_inv,hright] using hInv.hasDerivAt

end HarperSquare.ProveWalk
