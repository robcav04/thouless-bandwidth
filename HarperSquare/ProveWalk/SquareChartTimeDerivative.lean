import HarperSquare.ProveWalk.SquareChartComparison

/-! Lemma 6.4(i)--(ii): on an overlap, either elapsed
time coordinate has derivative one along the other coordinate's
actual trajectory. This proves local translation compatibility by
integration, without an additional flow assumption. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma SquareCurveTimeChart.overlap_time_derivative {x : ℝ} (A B : SquareCurveTimeChart x)
    (t : ℂ) (ht : t ∈ B.chart.target) (hA : B.chart.symm t ∈ A.chart.source) :
    HasDerivAt (fun s : ℂ => A.chart (B.chart.symm s)) 1 t := by
  let b : ℂ → TimePair := fun s => (B.affine.chart.symm s).val
  have hB : HasDerivAt b (Preprint.squareVelocity x B.side (b t)) t :=
    B.affine.inverse_velocity t (B.target ht)
  have hcont : ContinuousAt B.chart.symm t :=
    B.chart.symm.continuousOn.continuousAt (B.chart.open_target.mem_nhds ht)
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ B.chart.target ∧ B.chart.symm s ∈ A.chart.source := by
    filter_upwards [B.chart.open_target.mem_nhds ht,
      hcont.preimage_mem_nhds (A.chart.open_source.mem_nhds hA)] with s hs ha
    exact ⟨hs,ha⟩
  by_cases hs : A.side = B.side
  · have htime := A.overlap_same_side B hs t ht hA
    have hc := htime.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t hB
    rw [htime.2.2] at hc
    have heq : (fun s : ℂ => A.chart (B.chart.symm s)) =ᶠ[𝓝 t]
        (fun s => A.affine.time (b s)) := by
      filter_upwards [hnear] with s h
      exact (A.overlap_same_side B hs s h.1 h.2).1
    exact hc.congr_of_eventuallyEq heq
  · have htime := A.overlap_different_sides B hs t ht hA
    let F : ℂ → TimePair := fun s => quarticTransition (b s)
    have hT := (quarticTransition_analytic (b t) htime.1).differentiableAt.hasFDerivAt.comp_hasDerivAt t hB
    have hnot : (!B.side) = A.side :=
      (show ∀ a b : Bool, a ≠ b → (!b) = a from by decide) _ _ hs
    rw [quarticTransition_velocity x B.side (B.affine.chart.symm t) htime.1,hnot] at hT
    have hF : HasDerivAt F (Preprint.squareVelocity x A.side (F t)) t := hT
    have hc := htime.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t hF
    rw [htime.2.2.2] at hc
    have heq : (fun s : ℂ => A.chart (B.chart.symm s)) =ᶠ[𝓝 t]
        (fun s => A.affine.time (F s)) := by
      filter_upwards [hnear] with s h
      exact (A.overlap_different_sides B hs s h.1 h.2).2.1
    exact hc.congr_of_eventuallyEq heq

end HarperSquare.ProveWalk
