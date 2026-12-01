import HarperSquare.ProveResults.RateGeometry
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

/-- Proposition 9.1, Step 1: the compact angle integral of the principal
elliptic integrand is holomorphic. This lemma supplies the parameter-integral
bookkeeping, with the derivative dominated on a smaller compact disk. -/
lemma disk_angle_integral_analytic (F : ℂ × ℂ → ℂ)
    (hF : ∀ z : ℂ, ‖z‖ < 1 → ∀ θ : ℝ, AnalyticAt ℂ F (z,(θ:ℂ))) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ θ in (0:ℝ)..Real.pi/2, F (z,(θ:ℂ)))
      (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  let r := (1-‖z‖)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hnear (w : ℂ) (hw : w ∈ Metric.closedBall z r) : ‖w‖ < 1 := by
    have hnorm := norm_sub_norm_le w z
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    dsimp [r] at hw
    linarith
  let G : ℂ × ℂ → ℂ := fun p => fderiv ℂ F p (1,0)
  have hG (w : ℂ) (hw : ‖w‖ < 1) (θ : ℝ) : AnalyticAt ℂ G (w,(θ:ℂ)) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)).analyticAt _).comp (hF w hw θ).fderiv
  have hθF (w : ℂ) (hw : ‖w‖ < 1) : Continuous (fun θ : ℝ => F (w,(θ:ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hF w hw θ).continuousAt.comp
      (f := fun θ : ℝ => (w,(θ:ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
  have hθG (w : ℂ) (hw : ‖w‖ < 1) : Continuous (fun θ : ℝ => G (w,(θ:ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hG w hw θ).continuousAt.comp
      (f := fun θ : ℝ => (w,(θ:ℂ)))
      (continuous_const.prodMk Complex.continuous_ofReal).continuousAt
  have hc : ContinuousOn (fun p : ℂ × ℝ => G (p.1,(p.2:ℂ)))
      (Metric.closedBall z r ×ˢ Icc (0:ℝ) (Real.pi/2)) := by
    intro p hp
    exact ((hG p.1 (hnear p.1 hp.1) p.2).continuousAt.comp
      (f := fun p : ℂ × ℝ => (p.1,(p.2:ℂ)))
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall z r |>.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hd (w : ℂ) (hw : ‖w‖ < 1) (θ : ℝ) :
      HasDerivAt (fun v : ℂ => F (v,(θ:ℂ))) (G (w,(θ:ℂ))) w := by
    exact (hF w hw θ).differentiableAt.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_id w).prodMk (hasDerivAt_const w (θ:ℂ)))
  have hi := (hθF z hz').intervalIntegrable (μ := volume) (a := 0) (b := Real.pi/2)
  have hdint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w θ => F (w,(θ:ℂ))) (F' := fun w θ => G (w,(θ:ℂ)))
    (μ := volume.restrict (Ioc 0 (Real.pi/2))) (bound := fun _ => C)
    (s := Metric.ball z r) (Metric.ball_mem_nhds z hr)
    (by
      filter_upwards [Metric.ball_mem_nhds z hr] with w hw
      exact (hθF w (hnear w (Metric.ball_subset_closedBall hw))).aestronglyMeasurable)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le).mp hi)
    (hθG z hz').aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      intro w hw
      exact hC (w,θ) ⟨Metric.ball_subset_closedBall hw,⟨hθ.1.le,hθ.2⟩⟩)
    (integrable_const C)
    (by
      filter_upwards with θ
      intro w hw
      exact hd w (hnear w (Metric.ball_subset_closedBall hw)) θ)
  simpa only [intervalIntegral.integral_of_le Real.pi_div_two_pos.le] using
    hdint.2.differentiableAt.differentiableWithinAt

end HarperSquare.ProveResults

