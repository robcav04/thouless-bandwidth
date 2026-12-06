import HarperSquare.ProveWalk.OrbitPeriodMultiplier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Proposition 7.3 Step 3: a whole-period physical
integral is independent of the real-time origin chosen to match an
affine running state on its horizontal line. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma orbit_horizontal_start_integral {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T h : ℝ) (hper : Preprint.OrbitPeriod Γ T) (s : ℂ) (hsi : s.im = h) (n : ℕ) :
    (∫ v in (0:ℝ)..T, (shiftOrbit Γ s).w v^n) =
      ∫ v in (0:ℝ)..T, Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)^n := by
  let F : ℝ → ℂ := fun v => Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)^n
  have hFp : Function.Periodic F T := by
    intro v
    dsimp [F]
    have he : ((v+T:ℝ):ℂ)+(h:ℂ)*Complex.I = ((v:ℂ)+(h:ℂ)*Complex.I)+T := by push_cast; ring
    rw [he,orbit_period_multiplier Γ T hper]
  have hs : s = (s.re:ℂ)+(h:ℂ)*Complex.I := by apply Complex.ext <;> simp [hsi]
  have he : (fun v : ℝ => (shiftOrbit Γ s).w v^n) = (fun v : ℝ => F (v+s.re)) := by
    funext v
    change Γ.w ((v:ℂ)+s)^n = _
    dsimp [F]
    rw [hs,Complex.ofReal_add]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    congr 2
    ring
  rw [he,intervalIntegral.integral_comp_add_right]
  have hi := hFp.intervalIntegral_add_eq s.re 0
  simpa only [zero_add,add_comm T] using hi

end HarperSquare.ProveWalk
