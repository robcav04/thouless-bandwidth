import HarperSquare.ProveWalk.SquareCurveTimeCharts

/-! Proposition 6.5, Step 3: each finite affine image
point admits an actual time chart from the first quartic patch. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma true_curve_time_chart_at (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (p : Preprint.SquarePatch x) :
    ∃ D : SquareCurveTimeChart x, D.side = true ∧
      Preprint.squarePatchMap x true p ∈ D.chart.source := by
  obtain ⟨C,hp⟩ := square_time_chart_true x hx p
  have hEmb := (Preprint.one_site_compactification x hx).2.2.2.1 true
  exact lift_square_time_chart x true C hEmb p hp

end HarperSquare.ProveWalk
