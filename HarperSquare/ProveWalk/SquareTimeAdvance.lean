import HarperSquare.ProveWalk.SquareGlobalFlow
import HarperSquare.ProveWalk.ProperTimeCoordinates
import HarperSquare.ProveWalk.ScalarTimeIntegration

/-! Proposition 6.5, Steps 2--3: realize every actual
quartic time chart as a coordinate-preserving FlowChart for the
actual global model. This identifies the chart readout used when
integrating the node-image paths. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma SquareFlowModel.time_flow_chart {x : ℝ}
    [T2Space (Preprint.SquareCurve x)] [Nontrivial (Preprint.SquareCurve x)]
    (M : SquareFlowModel x) (D : SquareCurveTimeChart x)
    (p : Preprint.SquareCurve x) (hp : p ∈ D.chart.source) :
    ∃ C : Preprint.FlowChart (Preprint.SquareCurve x), p ∈ C.source ∧ C.source ⊆ D.chart.source ∧
      C.dim = 1 ∧ (∀ q (i : Fin C.dim), C.coord q i = D.chart q) ∧
      (∀ v (i : Fin C.dim), C.field v i = 1) ∧
      ∀ q ∈ C.source, (fun t : ℂ => M.flow.act t q) =ᶠ[𝓝 (0:ℂ)] (fun t => C.localFlow t q) := by
  obtain ⟨C,hpC,hsub,hdim,hcoord,hfield,hspec⟩ := proper_scalar_time_flow_coordinates D.chart p hp
  refine ⟨C,hpC,hsub,hdim,hcoord,hfield,?_⟩
  intro q hq
  exact (M.time_spec D q (hsub hq)).trans (hspec q hq).symm

lemma SquareCurveTimeChart.affine_time_evaluation {x : ℝ} (C : SquareCurveTimeChart x)
    (q : Preprint.SquarePatch x) (hq : Preprint.squarePatchMap x C.side q ∈ C.chart.source) :
    q ∈ C.affine.chart.source ∧
      C.chart (Preprint.squarePatchMap x C.side q) = C.affine.time q.val := by
  obtain ⟨a,ha,he,htime⟩ := C.source_lift _ hq
  have hqeq : a = q := square_patch_same_side_injective x C.side a q he
  subst a
  exact ⟨ha,htime.trans (C.affine.represents q ha)⟩

end HarperSquare.ProveWalk
