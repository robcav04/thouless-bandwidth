import HarperSquare.ProveWalk.QuarticPulledTime
import HarperSquare.ProveWalk.ShiftedNodeCurves

/-! Proposition 6.5, Steps 1--3: on an actual node
image, the quartic chart readout is its ambient holomorphic time
function, and its derivative is the pulled-back dual-time form. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma SquareCurveTimeChart.guarded_time_data {x : ℝ} (D : SquareCurveTimeChart x)
    (hs : D.side = true) (p : TimePair) (hp : p.2^2 = Preprint.squareQuartic x p.1)
    (hsource : guardedSquareCurve x p ∈ D.chart.source) :
    D.chart (guardedSquareCurve x p) = D.affine.time p ∧ AnalyticAt ℂ D.affine.time p ∧
      fderiv ℂ D.affine.time p (Preprint.squareVelocity x true p) = 1 := by
  let q := guardedSquarePatch x p
  have hval : q.val = p := guarded_square_patch_value x p hp
  have hm : Preprint.squarePatchMap x D.side q = guardedSquareCurve x p :=
    congrArg (fun side => Preprint.squarePatchMap x side q) hs
  have hq : Preprint.squarePatchMap x D.side q ∈ D.chart.source := by rw [hm]; exact hsource
  have he := D.affine_time_evaluation q hq
  have htime := he.2
  have han := D.affine.analytic q he.1
  have hd := D.affine.dual q he.1
  rw [hm,hval] at htime
  rw [hval] at han hd
  have hv : Preprint.squareVelocity x D.side p = Preprint.squareVelocity x true p :=
    congrArg (fun side => Preprint.squareVelocity x side p) hs
  have heval := congrArg (fun v : TimePair => fderiv ℂ D.affine.time p v) hv
  exact ⟨htime,han,heval.symm.trans hd⟩

lemma shifted_node_time_data {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (D : SquareCurveTimeChart x) (hs : D.side = true)
    (hD : shiftedNodeCurve x S j h (A i) (B i) k ∈ D.chart.source)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    AnalyticAt ℝ (fun s : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) s)) k ∧
    HasDerivAt (fun s : ℝ => D.chart (shiftedNodeCurve x S j h (A i) (B i) s))
      (quarticPulledTime D (A i (shiftedSource S j h k),B i (shiftedSource S j h k))
        (nodeDifferential (A i) (B i) (shiftedSource S j h k)
          (S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f (shiftedSource S j h k)))) k := by
  let γ := shiftedSource S j h
  let node : ℝ → TimePair := fun s => (A i (γ s),B i (γ s))
  let image := shiftedNodeCurve x S j h (A i) (B i)
  have hlevels := shifted_node_level_eventually S ht j h k hw hh η A B hpacket i
  have hl0 := hlevels.self_of_nhds
  have hq0 : (squareQuarticCoordinates (node k)).2^2 =
      Preprint.squareQuartic x (squareQuarticCoordinates (node k)).1 :=
    squareRadical_equation x (node k) ⟨hl0.2.1,hl0.2.2⟩ hl0.1
  have hdata := D.guarded_time_data hs (squareQuarticCoordinates (node k)) hq0 hD
  have hcont := shifted_node_curve_continuousAt S ht j h k hw hh η A B hpacket i hmap
  have hnearD : ∀ᶠ s in 𝓝 k, image s ∈ D.chart.source :=
    hcont.preimage_mem_nhds (D.chart.open_source.mem_nhds hD)
  have heq : (fun s : ℝ => D.chart (image s)) =ᶠ[𝓝 k]
      (fun s => D.affine.time (squareQuarticCoordinates (node s))) := by
    filter_upwards [hlevels,hnearD] with s hl hDs
    exact (D.guarded_time_data hs _
      (squareRadical_equation x (node s) ⟨hl.2.1,hl.2.2⟩ hl.1) hDs).1
  have hscalar := shifted_node_readout_analytic S j h k hw hh (A i) (B i) D.affine.time
    (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 (hpacket.2.2 i).2.2.2.1 hdata.2.1
  have hγ := S.shifted_velocity ht j h k hw hh
  have hn := analytic_node_curve_derivative (A i) (B i) γ k
    (S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f (γ k))
    (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 hγ
  have hF := (quartic_pulled_time_derivative D (node k) hl0.2.2 hdata.2.1).restrictScalars ℝ
  have hd := hF.comp_hasDerivAt k hn
  exact ⟨hscalar.congr heq.symm,hd.congr_of_eventuallyEq heq⟩

end HarperSquare.ProveWalk
