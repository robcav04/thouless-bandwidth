import HarperSquare.ProveWalk.FreeLevelTime
import HarperSquare.ProveWalk.ShiftedTangency
import HarperSquare.ProveWalk.ShiftedTimeSum

/-! Proposition 6.5, Steps 1--3: the elapsed-time rate
of an actual image path equals the derivative of any valid local
quartic time coordinate. Equality uses tangency and dual normalization,
so the pointwise choice of the ambient representative disappears. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma shifted_free_rate_eq_chart {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (j : Fin f.q) (h k : ℝ) (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (D : SquareCurveTimeChart x) (hs : D.side = true)
    (hD : shiftedNodeCurve x S j h (A i) (B i) k ∈ D.chart.source)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    freeTimeRate x hx (fun s : ℝ => (A i (shiftedSource S j h s),B i (shiftedSource S j h s))) k =
      deriv (fun s : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) s)) k := by
  have hl := (shifted_node_level_eventually S ht j h k hw hh η A B hpacket i).self_of_nhds
  have hdual := shifted_node_pulled_time_dual S ht j h k hw hh η A B hpacket i D hs hD
  have htan := shifted_node_derivative_tangent S ht j h k hw hh η A B hpacket i
  have he := free_level_time_tangent_eq x hx _ ⟨hl.2.1,hl.2.2⟩ hl.1
    (quarticPulledTime D (A i (shiftedSource S j h k),B i (shiftedSource S j h k))).toLinearMap
    hdual _ htan
  have hn := analytic_node_curve_derivative (A i) (B i) (shiftedSource S j h) k
    (S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f (shiftedSource S j h k))
    (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 (S.shifted_velocity ht j h k hw hh)
  change freeLevelTime x hx _ _ = _
  rw [he,hn.deriv]
  exact (shifted_node_time_data S ht j h k hw hh η A B hpacket i D hs hD hmap).2.deriv.symm

end HarperSquare.ProveWalk
