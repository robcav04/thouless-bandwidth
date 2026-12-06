import HarperSquare.ProveResults.RatePositive
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def diskCoefficient (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * iteratedDeriv n F 0

lemma analytic_iteratedDeriv (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n F) (Metric.ball 0 1) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact (ih z hz).deriv

lemma real_restriction_iteratedDeriv (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (n : ℕ)
    (x : ℝ) (hx : |x| < 1) :
    iteratedDeriv n (fun y : ℝ => F (y:ℂ)) x = iteratedDeriv n F (x:ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have he : iteratedDeriv n (fun y : ℝ => F (y:ℂ)) =ᶠ[𝓝 x]
        (fun y : ℝ => iteratedDeriv n F (y:ℂ)) := by
      have hn : ∀ᶠ y : ℝ in 𝓝 x, |y| < 1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds hx
      filter_upwards [hn] with y hy
      exact ih y hy
    rw [he.deriv_eq]
    exact ((analytic_iteratedDeriv F hF n (x:ℂ) (by simpa using hx)).differentiableAt.hasDerivAt.comp_ofReal).deriv

/-- Step 2: complex Cauchy coefficients agree with the real Taylor jets. -/
lemma diskCoefficient_real_restriction (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (n : ℕ) :
    diskCoefficient F n = taylor (fun y : ℝ => F (y:ℂ)) n := by
  rw [taylor, real_restriction_iteratedDeriv F hF n 0 (by norm_num)]
  simp only [diskCoefficient, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero]

lemma disk_hasSum (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => diskCoefficient F n * z^n) (F z) := by
  have hh := Complex.hasSum_taylorSeries_on_ball hF.differentiableOn
    (show z ∈ Metric.ball (0:ℂ) 1 by simpa using hz)
  convert hh using 1
  funext n
  simp only [diskCoefficient, sub_zero, smul_eq_mul]
  ring

lemma diskCoefficient_cauchy (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (r C : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖F z‖ ≤ C) (n : ℕ) :
    ‖diskCoefficient F n‖ ≤ C/r^n := by
  have hc : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr1
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hF.differentiableOn.diffContOnCl_ball hc)
    (fun z hz => hb z (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  rw [diskCoefficient, norm_mul, norm_inv]
  have hfac : ‖(n.factorial:ℂ)‖ = (n.factorial:ℝ) := by norm_cast
  rw [hfac]
  have hp : 0 < (n.factorial:ℝ) := by positivity
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * ((n.factorial:ℝ)*C/r^n) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp

end HarperSquare.ProveResults

