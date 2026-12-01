import HarperSquare.ProveResults.WalkCoarea
import HarperSquare.PreprintRotation

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma scan_continuous_momentum (f : Flux) (x : ℝ) (hx : x ∈ band) :
    Continuous (fun k => R f k (4*x)) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have ht : |4*x| < 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith [abs_lt.mpr hx]
  exact (prop7.analytic f k (4*x) ht).continuousAt.comp
    (f := fun a : ℝ => (a,4*x)) (continuous_id.prodMk continuous_const).continuousAt

lemma scan_nonnegative (f : Flux) (x : ℝ) (hx : x ∈ band) (k : ℝ) :
    0 ≤ R f k (4*x) := by
  apply ge_of_tendsto ((scan_continuous_momentum f x hx).continuousAt.tendsto.mono_left
    (show 𝓝[≠] k ≤ 𝓝 k from nhdsWithin_le_nhds))
  filter_upwards [StopProofs.running_punctured k] with a ha
  rw [R, if_neg ha, runningR]
  positivity

/-- Appendix B, bandwidth Step 2, even parity: monotonicity in cosine
places every running scan below one of the two stopped scans. -/
lemma even_scan_domination (f : Flux) (x : ℝ) (hx : x ∈ band) (hx0 : x ≠ 0)
    (hq : Even f.q)
    (hmono : ∀ a b : ℝ,
      realSign (chi f*x)*Real.cos a < realSign (chi f*x)*Real.cos b →
      R f a (4*x) < R f b (4*x)) (k : ℝ) :
    R f k (4*x) ≤ g f x + g f (-x) := by
  have hχ : chi f*x ≠ 0 := mul_ne_zero (FoldProofs.chi_nonzero_of_even f hq) hx0
  apply le_of_tendsto ((scan_continuous_momentum f x hx).continuousAt.tendsto.mono_left
    (show 𝓝[≠] k ≤ 𝓝 k from nhdsWithin_le_nhds))
  filter_upwards [StopProofs.running_punctured k] with a ha
  have hc : -1 < Real.cos a ∧ Real.cos a < 1 := by
    have hs := sq_pos_of_ne_zero ha
    have ht := Real.sin_sq_add_cos_sq a
    constructor <;> nlinarith [Real.neg_one_le_cos a, Real.cos_le_one a]
  rcases lt_or_gt_of_ne hχ with hn | hp
  · have hs : realSign (chi f*x) = -1 := by simp [realSign, hn, not_lt.mpr hn.le]
    have hh := hmono a Real.pi (by simp only [hs, Real.cos_pi]; linarith [hc.1])
    rw [prop7.pi f x hx] at hh
    exact hh.le.trans (le_add_of_nonneg_left (density_nonnegative f x))
  · have hs : realSign (chi f*x) = 1 := by simp [realSign, hp]
    have hh := hmono a 0 (by simp only [hs, Real.cos_zero]; linarith [hc.2])
    rw [prop7.zero f x hx] at hh
    exact hh.le.trans (le_add_of_nonneg_right (density_nonnegative f (-x)))

def walkPoisson (k : ℝ) (w : ℂ) : ℝ := (1-‖w‖^2)/‖phase (-k)-w‖^2

lemma poisson_denominator_positive (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) :
    0 < ‖phase (-k)-w‖^2 := by
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hh
  have he := congrArg norm (sub_eq_zero.mp hh)
  have hn : ‖phase (-k)‖ = 1 := by simp [phase, Complex.norm_exp]
  rw [hn] at he
  linarith

lemma imaginary_poisson_denominator (k : ℝ) (w : ℂ) (hw : w.re = 0) :
    ‖phase (-k)-w‖^2 = 1+w.im^2+2*Real.sin k*w.im := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    phase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, zero_add, mul_one, Real.exp_zero,
    one_mul, add_zero, Real.cos_neg, Real.sin_neg, hw]
  nlinarith [Real.sin_sq_add_cos_sq k]

/-- Appendix B, bandwidth Step 2, odd parity: the paired imaginary-disk
Poisson kernel is at most one when cos(2k) is nonnegative. -/
lemma imaginary_poisson_pair_bound (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1)
    (him : w.re = 0) (hk : 2*(Real.sin k)^2 ≤ 1) :
    walkPoisson k w + walkPoisson (-k) w ≤ 2 := by
  have hn : ‖w‖^2 = w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring
  have h₁ := poisson_denominator_positive k w hw
  have h₂ := poisson_denominator_positive (-k) w hw
  rw [imaginary_poisson_denominator k w him] at h₁
  rw [imaginary_poisson_denominator (-k) w him, Real.sin_neg] at h₂
  unfold walkPoisson
  rw [hn, imaginary_poisson_denominator k w him,
    imaginary_poisson_denominator (-k) w him, Real.sin_neg]
  rw [div_add_div (1-w.im^2) (1-w.im^2) h₁.ne' h₂.ne']
  apply (div_le_iff₀ (mul_pos h₁ h₂)).mpr
  have hp : 0 ≤ w.im^2*(1-2*(Real.sin k)^2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [sq_nonneg (w.im^2)]

lemma walkPoisson_continuous {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (k : ℝ) :
    Continuous (fun v => walkPoisson k (Γ.w v)) := by
  unfold walkPoisson
  apply (continuous_const.sub (Γ.continuous.norm.pow 2)).div
    ((continuous_const.sub Γ.continuous).norm.pow 2)
  intro v
  exact (poisson_denominator_positive k (Γ.w v) (Γ.disk v)).ne'

lemma odd_scan_domination (f : Flux) (x : ℝ) (hx : x ∈ band) (hx0 : x ≠ 0)
    (hq : Odd f.q) (k : ℝ) (hk : 2*(Real.sin k)^2 ≤ 1) :
    R f k (4*x) ≤ M x := by
  obtain ⟨Γ⟩ := input_rotation_interface.1 f x (abs_pos.mpr hx0) (abs_lt.mpr hx)
  have hi₁ := (walkPoisson_continuous Γ k).intervalIntegrable (μ := volume) (a := 0) (b := Γ.T)
  have hi₂ := (walkPoisson_continuous Γ (-k)).intervalIntegrable (μ := volume) (a := 0) (b := Γ.T)
  have hb : (∫ v in (0:ℝ)..Γ.T,
      walkPoisson k (Γ.w v) + walkPoisson (-k) (Γ.w v)) ≤ 2*Γ.T := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..Γ.T, (2:ℝ) := intervalIntegral.integral_mono_on
        Γ.positive_period.le (hi₁.add hi₂) intervalIntegrable_const
        (fun v _ => imaginary_poisson_pair_bound k (Γ.w v) (Γ.disk v)
          (Γ.odd_imaginary hq v) hk)
      _ = _ := by simp; ring
  rw [intervalIntegral.integral_add hi₁ hi₂] at hb
  have he := prop7.even_k f k (4*x) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx])
  have hp₁ := Γ.poisson k
  have hp₂ := Γ.poisson (-k)
  change R f k (4*x) = (2*Real.pi)⁻¹ * ∫ v in (0:ℝ)..Γ.T, walkPoisson k (Γ.w v) at hp₁
  change R f (-k) (4*x) = (2*Real.pi)⁻¹ * ∫ v in (0:ℝ)..Γ.T, walkPoisson (-k) (Γ.w v) at hp₂
  have hπ : 0 < 2*Real.pi := by positivity
  rw [he] at hp₂
  have hm := Γ.mean_time
  rw [div_eq_mul_inv] at hm
  have hh := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hπ.le)
  nlinarith

end HarperSquare.ProveResults
