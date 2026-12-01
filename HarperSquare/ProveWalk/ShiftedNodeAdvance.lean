import HarperSquare.ProveWalk.FiniteTimeTransport
import HarperSquare.ProveWalk.ShiftedRateContinuity
import HarperSquare.ProveWalk.SquareTimeAdvance

/-! Proposition 6.5, Steps 2--3: integrate the intrinsic
one-site time form along each fixed node-image path. Its own finite
time-chart subdivision leaves the original node subdivision unchanged. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma shifted_node_advance {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    [T2Space (Preprint.SquareCurve x)] [Nontrivial (Preprint.SquareCurve x)]
    (M : SquareFlowModel x) (S : BranchStrip C) (ht : |4*x| < 4)
    (hx : 0 < |x| ∧ |x| < 1) (j : Fin f.q) (h : ℝ) (hh : h ≠ 0)
    (a b : ℝ) (hab : a ≤ b)
    (hw : ∀ k ∈ Icc a b, (k:ℂ)+h*Complex.I ∈ branchStripInterior S)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : ∀ k ∈ Icc a b, NodeImagePacket f (shiftedSource S j h k) η A B)
    (i : Fin (2*f.q-1)) (hmap : Continuous (Preprint.squarePatchMap x true)) :
    M.flow.act (∫ s in a..b, freeTimeRate x hx
      (fun k : ℝ => (A i (shiftedSource S j h k),B i (shiftedSource S j h k))) s)
      (shiftedNodeCurve x S j h (A i) (B i) a) =
        shiftedNodeCurve x S j h (A i) (B i) b := by
  let γ := shiftedNodeCurve x S j h (A i) (B i)
  let rate := freeTimeRate x hx
    (fun k : ℝ => (A i (shiftedSource S j h k),B i (shiftedSource S j h k)))
  have hγ : ContinuousOn γ (Icc a b) := fun k hk =>
    (shifted_node_curve_continuousAt S ht j h k (hw k hk) hh η A B (hpacket k hk) i hmap).continuousWithinAt
  have hr : ContinuousOn rate (Icc a b) := fun k hk =>
    (shifted_free_rate_continuousAt S ht hx j h k (hw k hk) hh η A B (hpacket k hk) i hmap).continuousWithinAt
  apply finite_time_transport M.flow γ rate a b hab hγ hr
  intro k hk
  obtain ⟨D,hs,hD⟩ := shifted_true_time_chart_at S ht hx j h k (hw k hk) hh η A B (hpacket k hk) i
  obtain ⟨F,hF,hsub,hdim,hcoord,hfield,hmatch⟩ := M.time_flow_chart D (γ k) hD
  refine ⟨⟨F,D.chart,hdim,hcoord,hfield,hmatch,?_⟩,hF⟩
  intro s hsab hsF
  have hsc : s ∈ Icc a b := ⟨hsab.1.le,hsab.2.le⟩
  have hsD := hsub hsF
  have he := shifted_free_rate_eq_chart S ht hx j h s (hw s hsc) hh η A B
    (hpacket s hsc) i D hs hsD hmap
  have han := (shifted_node_time_data S ht j h s (hw s hsc) hh η A B
    (hpacket s hsc) i D hs hsD hmap).1
  change HasDerivAt (fun t : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) t)) (rate s) s
  rw [show rate s = deriv (fun t : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) t)) s from he]
  exact han.differentiableAt.hasDerivAt

end HarperSquare.ProveWalk
