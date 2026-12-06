import HarperSquare.ProveWalk.SquareGlobalFlow
import HarperSquare.ProveWalk.OpenTimeOrbits

/-! Proposition 6.5, Step 3: the actual compact quartic
flow reaches all points from one chosen physical base point. Open
local time charts make its orbits open, and connectedness supplies
the connector times used when basing the closed image loops. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma SquareFlowModel.open_orbits {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) :
    ∀ p, IsOpen (Set.range (fun t => M.flow.act t p)) := by
  apply flow_open_orbits_of_time_charts M.flow
  intro p
  obtain ⟨C,hp⟩ := square_curve_time_chart_at x hx p
  exact ⟨C.chart,hp,M.time_spec C p hp⟩

lemma SquareFlowModel.transitive {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (p q : Preprint.SquareCurve x) :
    ∃ t : ℂ, M.flow.act t p = q := by
  letI : PreconnectedSpace (Preprint.SquareCurve x) :=
    (Preprint.one_site_compactification x hx).2.2.1
  exact flow_transitive_of_open_orbits M.flow (M.open_orbits hx) p q

end HarperSquare.ProveWalk
