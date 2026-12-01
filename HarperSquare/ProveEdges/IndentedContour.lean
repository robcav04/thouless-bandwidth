import HarperSquare.ProveEdges.FiniteContourBalance
import HarperSquare.ProveEdges.ContourGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex MeasureTheory Filter Set
namespace HarperSquare.ProveEdges

/-- Close the indented upper contour, shrink every clockwise small
semicircle, then send the large semicircle to infinity. Proposition
9.2, Steps 1–3; the real part is integrable even at interior poles. -/
lemma indented_upper_contour_real_identity (F : ℂ → ℂ) (bad : Finset ℝ)
    (A : ℝ → ℂ) (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (hc : ContinuousOn F (regularUpperBoundary bad))
    (hi : Integrable (fun E : ℝ => (F (E:ℂ)).re))
    (hres : ∀ E ∈ bad, Tendsto (fun w : ℂ => (w-(E:ℂ))*F w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 (A E)))
    (hlarge : Tendsto (fun R : ℝ => energyArc F R 0 Real.pi) atTop (𝓝 0)) :
    (∫ E : ℝ, (F (E:ℂ)).re) = -∑ E ∈ bad, (-Real.pi*Complex.I*A E).re := by
  classical
  let J : ℝ → ℝ := fun t => (radialEnergyIntegral F (t:ℂ)).re
  let L : ℝ → ℝ := fun E => (-Real.pi*Complex.I*A E).re
  have hjumps (E : ℝ) (hE : E ∈ bad) :
      Tendsto (fun r : ℝ => J (E-r)-J (E+r)) (𝓝[>] 0) (𝓝 (L E)) :=
    small_arc_primitive_jump F bad hF hc E (A E) (hres E hE)
  let B : ℝ := 1+∑ E ∈ bad, |E|
  have hB : 0 < B := by
    have hh := Finset.sum_nonneg (s := bad) (fun E _ => abs_nonneg E)
    dsimp [B]
    linarith
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ E in -R..R, (F (E:ℂ)).re)+(energyArc F R 0 Real.pi).re = -∑ E ∈ bad, L E := by
    filter_upwards [eventually_ge_atTop B] with R hR
    have hRp : 0 < R := hB.trans_le hR
    have habs (E : ℝ) (hE : E ∈ bad) : |E| < R := by
      have hh := Finset.single_le_sum (fun e _ => abs_nonneg e) hE
      dsimp [B] at hR
      linarith
    have hfin := finite_indented_real_balance bad (fun E : ℝ => (F (E:ℂ)).re) J L
      (fun _ _ => hi.intervalIntegrable) hjumps (-R) R (by linarith)
      (fun E hE => abs_lt.mp (habs E hE)) (by
        intro u v _ huv _ havoid
        have hcont : ContinuousOn (fun t : ℝ => F (t:ℂ)) (Icc u v) := by
          apply hc.comp Complex.continuous_ofReal.continuousOn
          intro t ht
          refine ⟨by simp, ?_⟩
          intro _ he
          exact havoid t (by simpa using he) ht
        have hint : IntervalIntegrable (fun t : ℝ => F (t:ℂ)) volume u v := by
          apply ContinuousOn.intervalIntegrable
          simpa only [uIcc_of_le huv] using hcont
        calc
          _ = (∫ t in u..v, F (t:ℂ)).re := intervalIntegral.intervalIntegral_re hint
          _ = J u-J v := by
            rw [straight_boundary_piece F bad hF hc u v huv havoid, Complex.sub_re])
    have hpath : MapsTo (fun θ => (0:ℂ)+circleMap 0 R θ)
        (uIcc (0:ℝ) Real.pi) (regularUpperBoundary bad) := by
      rw [uIcc_of_le Real.pi_pos.le]
      apply upper_circle_avoids_finite bad 0 R hRp
      intro e he
      simpa only [sub_zero] using ne_of_lt (habs e he)
    have hbig := circular_boundary_piece F bad hF hc 0 R 0 Real.pi hpath
    simp only [zero_add, (circle_endpoints R).1, (circle_endpoints R).2.1] at hbig
    have hbig' : (energyArc F R 0 Real.pi).re = J R-J (-R) := by
      simpa only [energyArc, J, Complex.sub_re, Complex.ofReal_neg] using congrArg Complex.re hbig
    rw [hfin, hbig']
    ring
  have ht := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).add
    (Complex.continuous_re.continuousAt.tendsto.comp hlarge)
  simp only [Complex.zero_re, add_zero] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm)))

end HarperSquare.ProveEdges
