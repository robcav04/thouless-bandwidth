import HarperSquare.ProveWalk.MatrixScalingLimits
import Mathlib.Topology.Algebra.Order.Field

/-! Proposition 7.3 Step 1: a nonzero leading coefficient
of the scaled transfer trace gives the large positive or negative endpoint
values used by the intermediate value tunings. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma scaled_positive_atTop (F : ℝ → ℝ) (q : ℕ) (hq : 0 < q) (c : ℝ) (hc : 0 < c)
    (hlim : Tendsto (fun A : ℝ => (A^q)⁻¹*F A) atTop (𝓝 c)) : Tendsto F atTop atTop := by
  have hp : Tendsto (fun A : ℝ => A^q) atTop atTop := tendsto_pow_atTop hq.ne'
  have hh := hlim.pos_mul_atTop hc hp
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  field_simp [ne_of_gt hA]

lemma complex_scaled_real_positive_atTop (F : ℝ → ℂ) (q : ℕ) (hq : 0 < q) (c : ℂ)
    (hc : 0 < c.re)
    (hlim : Tendsto (fun A : ℝ => ((A:ℂ)^q)⁻¹*F A) atTop (𝓝 c)) :
    Tendsto (fun A : ℝ => (F A).re) atTop atTop := by
  have hcast (A : ℝ) : ((A:ℂ)^q)⁻¹ = Complex.ofReal ((A^q)⁻¹) := by push_cast; rfl
  have hh := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hr : Tendsto (fun A : ℝ => (A^q)⁻¹*(F A).re) atTop (𝓝 c.re) := by
    simpa only [Function.comp_def,hcast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh
  exact scaled_positive_atTop (fun A => (F A).re) q hq c.re hc hr

lemma complex_scaled_real_negative (F : ℝ → ℂ) (q : ℕ) (hq : 0 < q) (c : ℂ)
    (hc : c.re < 0)
    (hlim : Tendsto (fun A : ℝ => ((A:ℂ)^q)⁻¹*F A) atTop (𝓝 c)) :
    ∀ b : ℝ, ∀ᶠ A : ℝ in atTop, (F A).re < b := by
  have hn : Tendsto (fun A : ℝ => ((A:ℂ)^q)⁻¹*(-F A)) atTop (𝓝 (-c)) := by
    simpa only [mul_neg] using hlim.neg
  have hp := complex_scaled_real_positive_atTop (fun A => -F A) q hq (-c)
    (by simpa only [Complex.neg_re] using neg_pos.mpr hc) hn
  intro b
  filter_upwards [hp.eventually_gt_atTop (-b)] with A hA
  simp only [Complex.neg_re] at hA
  linarith

end HarperSquare.ProveWalk
