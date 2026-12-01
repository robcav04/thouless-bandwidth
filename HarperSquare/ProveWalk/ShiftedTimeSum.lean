import HarperSquare.ProveWalk.SquareImageReadouts
import HarperSquare.ProveWalk.ProvidedTimeForms

/-! Proposition 6.5, Steps 1--2: the actual scalar
elapsed-time readouts on all displaced node paths, with multiplicity
and both signs, sum to 2q times the continued source speed. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma shifted_node_pulled_time_dual {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (D : SquareCurveTimeChart x) (hs : D.side = true)
    (hD : shiftedNodeCurve x S j h (A i) (B i) k ∈ D.chart.source) :
    quarticPulledTime D (A i (shiftedSource S j h k),B i (shiftedSource S j h k))
      (Preprint.flowVelocity freeFlux (A i (shiftedSource S j h k),B i (shiftedSource S j h k))) = 1 := by
  have hl := (shifted_node_level_eventually S ht j h k hw hh η A B hpacket i).self_of_nhds
  apply quartic_pulled_time_dual D hs _ ⟨hl.2.1,hl.2.2⟩ hl.1
  rw [← guarded_square_image_eq x _ ⟨hl.2.1,hl.2.2⟩ hl.1]
  exact hD

lemma shifted_node_time_sum {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B)
    (Dp Dm : Fin (2*f.q-1) → SquareCurveTimeChart x)
    (hsides : ∀ i, (Dp i).side = true ∧ (Dm i).side = true)
    (hsource : ∀ i, shiftedNodeCurve x S j h (A i) (B i) k ∈ (Dp i).chart.source ∧
      shiftedNodeCurve x S j h (fun p => -A i p) (fun p => -B i p) k ∈ (Dm i).chart.source)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    (∑ i, (deriv (fun s : ℝ => (Dp i).chart (shiftedNodeCurve x S j h (A i) (B i) s)) k+
      deriv (fun s : ℝ => (Dm i).chart
        (shiftedNodeCurve x S j h (fun p => -A i p) (fun p => -B i p) s)) k)) =
      2*(f.q:ℂ)*S.speed j ((k:ℂ)+h*Complex.I) := by
  let p := shiftedSource S j h k
  let c := S.speed j ((k:ℂ)+h*Complex.I)
  let v := c • Preprint.flowVelocity f p
  let τp : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ := fun i =>
    (quarticPulledTime (Dp i) (A i p,B i p)).toLinearMap
  let τm : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ := fun i =>
    (quarticPulledTime (Dm i) (-A i p,-B i p)).toLinearMap
  have hneg := node_image_packet_neg f p η A B hpacket
  have hdual : ∀ i, τp i (Preprint.flowVelocity freeFlux (A i p,B i p)) = 1 ∧
      τm i (Preprint.flowVelocity freeFlux (-A i p,-B i p)) = 1 := by
    intro i
    constructor
    · exact shifted_node_pulled_time_dual S ht j h k hw hh η A B hpacket i
        (Dp i) (hsides i).1 (hsource i).1
    · exact shifted_node_pulled_time_dual S ht j h k hw hh η
        (fun i p => -A i p) (fun i p => -B i p) hneg i (Dm i) (hsides i).2 (hsource i).2
  have him : (((k:ℂ)+h*Complex.I)).im ≠ 0 := by simpa using hh
  have hθ : Dtheta f p.1 p.2 ≠ 0 := S.complex_Dtheta_ne_zero ht j _ hw him
  have hregular : levelDifferential f p ≠ 0 := (flow_regular_of_Dtheta f p hpacket.1 hθ).1
  have hrates := node_flow_rates_of_duals f p hpacket.1 hregular η hpacket.2.1 A B hpacket.2.2
    τp τm hdual c
  have hderp : ∀ i, deriv (fun s : ℝ => (Dp i).chart (shiftedNodeCurve x S j h (A i) (B i) s)) k =
      τp i (nodeDifferential (A i) (B i) p v) := by
    intro i
    exact (shifted_node_time_data S ht j h k hw hh η A B hpacket i
      (Dp i) (hsides i).1 (hsource i).1 hmap).2.deriv
  have hderm : ∀ i, deriv (fun s : ℝ => (Dm i).chart
      (shiftedNodeCurve x S j h (fun p => -A i p) (fun p => -B i p) s)) k =
      τm i (nodeDifferential (fun p => -A i p) (fun p => -B i p) p v) := by
    intro i
    exact (shifted_node_time_data S ht j h k hw hh η (fun i p => -A i p) (fun i p => -B i p)
      hneg i (Dm i) (hsides i).2 (hsource i).2 hmap).2.deriv
  simp_rw [hderp,hderm]
  exact hrates

end HarperSquare.ProveWalk
