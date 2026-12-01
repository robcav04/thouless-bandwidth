import HarperSquare.ProveWalk.ShiftedRateEquality
import HarperSquare.ProveWalk.SquareTrueTimeCharts

/-! Proposition 6.5, Step 2: the intrinsic elapsed-time
rate on a fixed node-image path is continuous. Near each point it
equals the derivative of one actual holomorphic time coordinate. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma shifted_true_time_chart_at {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1)) :
    ∃ D : SquareCurveTimeChart x, D.side = true ∧
      shiftedNodeCurve x S j h (A i) (B i) k ∈ D.chart.source := by
  have hl := (shifted_node_level_eventually S ht j h k hw hh η A B hpacket i).self_of_nhds
  let p : TimePair := (A i (shiftedSource S j h k),B i (shiftedSource S j h k))
  let q := squareImagePatch x p ⟨hl.2.1,hl.2.2⟩ hl.1
  obtain ⟨D,hs,hq⟩ := true_curve_time_chart_at x hx q
  refine ⟨D,hs,?_⟩
  change guardedSquareCurve x (squareQuarticCoordinates p) ∈ D.chart.source
  rw [guarded_square_image_eq x p ⟨hl.2.1,hl.2.2⟩ hl.1]
  exact hq

lemma shifted_free_rate_continuousAt_with_chart {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (D : SquareCurveTimeChart x) (hs : D.side = true)
    (hD : shiftedNodeCurve x S j h (A i) (B i) k ∈ D.chart.source)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    ContinuousAt (freeTimeRate x hx
      (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s)))) k := by
  have hγ := (S.shifted_analytic j h k hw hh).continuousAt.tendsto
  have hpackets := hγ.eventually
    (node_image_packet_eventually f (shiftedSource S j h k) η A B hpacket)
  have hline : ContinuousAt (fun s : ℝ => (s:ℂ)+h*Complex.I) k := by fun_prop
  have hstrip : ∀ᶠ (s : ℝ) in 𝓝 k, (s:ℂ)+h*Complex.I ∈ branchStripInterior S :=
    hline.preimage_mem_nhds ((branchStripInterior_open S).mem_nhds hw)
  have himage := shifted_node_curve_continuousAt S ht j h k hw hh η A B hpacket i hmap
  have hnear : ∀ᶠ s in 𝓝 k, shiftedNodeCurve x S j h (A i) (B i) s ∈ D.chart.source :=
    himage.preimage_mem_nhds (D.chart.open_source.mem_nhds hD)
  have heq : freeTimeRate x hx (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s)))
      =ᶠ[𝓝 k] deriv (fun s : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) s)) := by
    filter_upwards [hpackets,hstrip,hnear] with s hps hws hDs
    exact shifted_free_rate_eq_chart S ht hx j h s hws hh η A B hps i D hs hDs hmap
  have hanalytic := (shifted_node_time_data S ht j h k hw hh η A B hpacket i D hs hD hmap).1
  exact hanalytic.deriv.continuousAt.congr_of_eventuallyEq heq

lemma shifted_free_rate_continuousAt {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    ContinuousAt (freeTimeRate x hx
      (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s)))) k := by
  obtain ⟨D,hs,hD⟩ := shifted_true_time_chart_at S ht hx j h k hw hh η A B hpacket i
  exact shifted_free_rate_continuousAt_with_chart S ht hx j h k hw hh η A B hpacket i D hs hD hmap

end HarperSquare.ProveWalk
