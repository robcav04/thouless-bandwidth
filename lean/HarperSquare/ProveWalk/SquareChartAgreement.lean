import HarperSquare.ProveWalk.SquareChartTimeDerivative
import HarperSquare.ProveWalk.TimeTranslation

/-! Lemma 6.4(i)--(ii): integrate the overlap time
derivative and use the chart inverse. The actual quartic time
translations agree as germs at every common source point. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma SquareCurveTimeChart.time_translation_agrees {x : ℝ} (A B : SquareCurveTimeChart x)
    (p : Preprint.SquareCurve x) (hpA : p ∈ A.chart.source) (hpB : p ∈ B.chart.source) :
    (fun t : ℂ => A.chart.symm (A.chart p+t)) =ᶠ[𝓝 (0:ℂ)]
      (fun t => B.chart.symm (B.chart p+t)) := by
  let t₀ := B.chart p
  let F : ℂ → ℂ := fun s => A.chart (B.chart.symm s)
  have ht₀ : t₀ ∈ B.chart.target := B.chart.map_source hpB
  have hA₀ : B.chart.symm t₀ ∈ A.chart.source := by
    rwa [B.chart.left_inv hpB]
  have hcont : ContinuousAt B.chart.symm t₀ :=
    B.chart.symm.continuousOn.continuousAt (B.chart.open_target.mem_nhds ht₀)
  have hnear : ∀ᶠ s in 𝓝 t₀, s ∈ B.chart.target ∧ B.chart.symm s ∈ A.chart.source := by
    filter_upwards [B.chart.open_target.mem_nhds ht₀,
      hcont.preimage_mem_nhds (A.chart.open_source.mem_nhds hA₀)] with s hs ha
    exact ⟨hs,ha⟩
  have hD : ∀ᶠ s in 𝓝 t₀, HasDerivAt F 1 s := by
    filter_upwards [hnear] with s hs
    exact A.overlap_time_derivative B s hs.1 hs.2
  have heq := local_translation_of_derivative_one F t₀ hD
  have hF₀ : F t₀ = A.chart p := by
    change A.chart (B.chart.symm (B.chart p)) = _
    rw [B.chart.left_inv hpB]
  have hline : Tendsto (fun t : ℂ => t₀+t) (𝓝 (0:ℂ)) (𝓝 t₀) := by
    have hc : ContinuousAt (fun t : ℂ => t₀+t) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hc.tendsto
  filter_upwards [hline.eventually heq,hline.eventually hnear] with t he ht
  have htime : A.chart (B.chart.symm (t₀+t)) = A.chart p+t := by
    change F (t₀+t) = _
    calc
      _ = F t₀+(t₀+t-t₀) := he
      _ = A.chart p+t := by rw [hF₀]; ring
  have hleft := A.chart.left_inv ht.2
  rw [htime] at hleft
  exact hleft

end HarperSquare.ProveWalk
