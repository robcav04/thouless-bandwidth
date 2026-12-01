import HarperSquare.ProveWalk.FixedPhysicalStrip
import HarperSquare.ProveWalk.OrbitPeriodMultiplier
import HarperSquare.ProveWalk.ContourShift

/-! Proposition 7.3 Step 3: shift nonnegative powers of
the actual multiplier from the upper physical line onto the fixed orbit.
Analyticity includes the boundary and zeros; periodic vertical sides cancel. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma strip_power_contour_shift {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T h : ℝ) (hpos : 0 < h) (hper : Preprint.OrbitPeriod Γ T)
    (hupper : ∀ v : ℝ, ‖Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)‖ = 1)
    (hstrip : ∀ t : ℂ, |t.im| < h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖ < 1) (n : ℕ) :
    (∫ v in (0:ℝ)..T, Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)^n) =
      ∫ v in (0:ℝ)..T, Γ.w v^n := by
  apply rectangle_contour_shift (fun t => Γ.w t^n) T h
  · intro t htRe htIm
    have hI : 0 ≤ t.im ∧ t.im ≤ h := by
      simpa only [uIcc_of_le hpos.le,mem_Icc] using htIm
    have hwa : AnalyticAt ℂ Γ.w t := by
      rcases lt_or_eq_of_le hI.2 with hi | hi
      · exact (hstrip t (by rw [abs_of_nonneg hI.1]; exact hi)).1
      · have he : t = (t.re:ℂ)+(h:ℂ)*Complex.I := by
          apply Complex.ext <;> simp [hi]
        have hw : ‖Γ.w t‖ = 1 := by rw [he]; exact hupper t.re
        have hwn : Γ.w t ≠ 0 := by intro hz; rw [hz,norm_zero] at hw; norm_num at hw
        exact meromorphic_nf_analytic_of_ne_zero Γ.w t (Γ.w_meromorphic (mem_univ t)) hwn
    exact (hwa.pow n).differentiableAt
  · intro y hy
    have he := orbit_period_multiplier Γ T hper ((y:ℂ)*Complex.I)
    simpa only [add_comm] using congrArg (fun z : ℂ => z^n) he

end HarperSquare.ProveWalk
