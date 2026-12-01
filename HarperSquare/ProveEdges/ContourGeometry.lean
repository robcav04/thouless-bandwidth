import HarperSquare.ProveEdges.ContourPieces
import HarperSquare.ProveEdges.StrictBoundaryArcs

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Complex Set Filter
namespace HarperSquare.ProveEdges

lemma upper_circle_avoids_finite (bad : Finset ℝ) (E r : ℝ) (hr : 0 < r)
    (havoid : ∀ e ∈ bad, |e-E| ≠ r) :
    MapsTo (fun θ => (E:ℂ)+circleMap 0 r θ) (Icc (0:ℝ) Real.pi) (regularUpperBoundary bad) := by
  intro θ hθ
  have hup : 0 ≤ ((E:ℂ)+circleMap 0 r θ).im := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, circleMap_zero_im]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  refine ⟨hup, ?_⟩
  intro hi he
  have hw : ((((E:ℂ)+circleMap 0 r θ).re:ℝ):ℂ) = (E:ℂ)+circleMap 0 r θ := by
    apply Complex.ext <;> simp [hi]
  have hn : |((E:ℂ)+circleMap 0 r θ).re-E| = r := by
    have hh : ‖(((((E:ℂ)+circleMap 0 r θ).re:ℝ):ℂ))-(E:ℂ)‖ = r := by
      rw [hw, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr]
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hh
  exact havoid _ he hn

lemma small_upper_circle_avoids (bad : Finset ℝ) (E : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      MapsTo (fun θ => (E:ℂ)+circleMap 0 r θ) (Icc (0:ℝ) Real.pi) (regularUpperBoundary bad) := by
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ e ∈ bad, e ≠ E → r < |e-E| := by
    rw [eventually_all_finset]
    intro e he
    by_cases heq : e = E
    · exact Eventually.of_forall (fun _ hn => (hn heq).elim)
    · have hp : 0 < |e-E| := abs_pos.mpr (sub_ne_zero.mpr heq)
      filter_upwards [Ioo_mem_nhdsGT hp] with r hr _
      exact hr.2
  filter_upwards [self_mem_nhdsWithin, hh] with r hr hh
  refine ⟨hr, upper_circle_avoids_finite bad E r hr ?_⟩
  intro e he
  by_cases heq : e = E
  · simpa [heq] using (ne_of_lt (show 0 < r from hr))
  · exact ne_of_gt (hh e he heq)

lemma boundary_circle_integrable (F : ℂ → ℂ) (bad : Finset ℝ)
    (hc : ContinuousOn F (regularUpperBoundary bad)) (E r : ℝ)
    (hpath : MapsTo (fun θ => (E:ℂ)+circleMap 0 r θ) (Icc (0:ℝ) Real.pi) (regularUpperBoundary bad)) :
    IntervalIntegrable (fun θ => (circleMap 0 r θ*Complex.I)*F ((E:ℂ)+circleMap 0 r θ))
      volume Real.pi 0 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_ge Real.pi_pos.le]
  exact ((continuous_circleMap 0 r).mul_const Complex.I).continuousOn.mul
    (hc.comp (continuous_const.add (continuous_circleMap 0 r)).continuousOn hpath)

/-- The clockwise small arc gives the jump of the common primitive.
Combined with its residue limit this is exactly the indentation term. -/
lemma small_arc_primitive_jump (F : ℂ → ℂ) (bad : Finset ℝ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (hc : ContinuousOn F (regularUpperBoundary bad)) (E : ℝ) (A : ℂ)
    (hres : Tendsto (fun w : ℂ => (w-(E:ℂ))*F w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 A)) :
    Tendsto (fun r : ℝ => (radialEnergyIntegral F ((E-r:ℝ):ℂ)).re-
      (radialEnergyIntegral F ((E+r:ℝ):ℂ)).re) (𝓝[>] 0)
      (𝓝 (-Real.pi*Complex.I*A).re) := by
  have hev := small_upper_circle_avoids bad E
  have hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable
      (fun θ => (circleMap 0 r θ*Complex.I)*F ((E:ℂ)+circleMap 0 r θ)) volume Real.pi 0 := by
    filter_upwards [hev] with r hr
    exact boundary_circle_integrable F bad hc E r hr.2
  have hres' : Tendsto (fun w : ℂ => (w-(E:ℂ))*F w)
      (𝓝[{w : ℂ | 0 < (w-(E:ℂ)).im}] (E:ℂ)) (𝓝 A) := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hres
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    (clockwise_strict_boundary_residue_limit F E A hres' hint)
  apply hh.congr'
  filter_upwards [hev] with r hr
  have hp := circular_boundary_piece F bad hF hc (E:ℂ) r Real.pi 0
    (by simpa only [uIcc_of_ge Real.pi_pos.le] using hr.2)
  change (clockwiseBoundaryArc F (E:ℂ) r).re = _
  rw [clockwiseBoundaryArc, hp, (circle_endpoints r).2.1, (circle_endpoints r).1,
    Complex.sub_re]
  push_cast
  rfl

end HarperSquare.ProveEdges
