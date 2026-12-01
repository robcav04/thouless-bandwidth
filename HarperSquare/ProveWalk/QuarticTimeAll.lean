import HarperSquare.ProveWalk.QuarticVerticalTime
import HarperSquare.ProveWalk.QuarticTimeSign

/-! Lemma 6.4(ii): the nonvanishing quartic velocity
selects one of the two implicit coordinates at every point, and
the elapsed-time chart is holomorphic on both affine patches.
The nonvanishing velocity is supplied by one_site_compactification. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma square_time_chart_true (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (p : Preprint.SquarePatch x) : ∃ C : SquareTimeChart x true, p ∈ C.chart.source := by
  by_cases hR : p.val.2 = 0
  · have hV : Preprint.squareVelocity x true p.val ≠ 0 :=
      ((Preprint.one_site_compactification x hx).2.2.2.2.1 true p).1
    have hsecond : p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1 ≠ 0 := by
      intro hs
      apply hV
      change (p.val.2/2,p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1) = (0,0)
      rw [hR,hs]
      norm_num
    exact square_time_chart_vertical x p hsecond
  · exact square_time_chart_nonbranch x p hR

lemma square_time_chart_at (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (side : Bool) (p : Preprint.SquarePatch x) :
    ∃ C : SquareTimeChart x side, p ∈ C.chart.source := by
  cases side with
  | false =>
    obtain ⟨C,hp⟩ := square_time_chart_true x hx p
    exact ⟨C.opposite,C.mem_opposite_source p hp⟩
  | true => exact square_time_chart_true x hx p

end HarperSquare.ProveWalk
