import HarperSquare.PreprintRotation
import HarperSquare.LayerProofs.Symmetry
import HarperSquare.ProveSite.CutCalibration

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.MainSteps

def poissonKernel (k : ℝ) (w : ℂ) : ℝ := (1-‖w‖^2)/‖phase (-k)-w‖^2

lemma poisson_components (k : ℝ) (w : ℂ) :
    poissonKernel k w = (1-w.re^2-w.im^2)/
      (1-2*w.re*Real.cos k+2*w.im*Real.sin k+w.re^2+w.im^2) := by
  dsimp [poissonKernel]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    phase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Real.cos_neg,Real.sin_neg]
  congr 1 <;> nlinarith [Real.sin_sq_add_cos_sq k]

lemma poisson_den_pos (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) :
    0 < ‖phase (-k)-w‖^2 := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  have heq : w = phase (-k) := (sub_eq_zero.mp he).symm
  simpa [heq,phase,Complex.norm_exp] using hw

/-- The paired imaginary Poisson kernel in the proof of Corollary 3.4(i).
The public counterpart `Preprint.scanPoisson_paired` delegates to this
shared lower-level identity, also used by Appendix B.4. -/
lemma paired_poisson_formula (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) (him : w.re = 0) :
    (poissonKernel k w+poissonKernel (-k) w)/2 =
      (1-w.im^4)/(1+2*w.im^2*Real.cos (2*k)+w.im^4) := by
  have h₁ := poisson_den_pos k w hw
  have h₂ := poisson_den_pos (-k) w hw
  have hd₁ : 0 < 1+2*w.im*Real.sin k+w.im^2 := by
    have he : ‖phase (-k)-w‖^2 = 1+2*w.im*Real.sin k+w.im^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Real.cos_neg, Real.sin_neg, him]
      nlinarith [Real.sin_sq_add_cos_sq k]
    rwa [he] at h₁
  have hd₂ : 0 < 1-2*w.im*Real.sin k+w.im^2 := by
    have he : ‖phase (-(-k))-w‖^2 = 1-2*w.im*Real.sin k+w.im^2 := by
      simp only [neg_neg, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him]
      nlinarith [Real.sin_sq_add_cos_sq k]
    rwa [he] at h₂
  have hden : 1+2*w.im^2*Real.cos (2*k)+w.im^4 =
      (1+2*w.im*Real.sin k+w.im^2)*(1-2*w.im*Real.sin k+w.im^2) := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq k,
      congrArg (fun t : ℝ => 4*w.im^2*t) (Real.sin_sq_add_cos_sq k)]
  have hd : 0 < 1+2*w.im^2*Real.cos (2*k)+w.im^4 := by
    rw [hden]
    exact mul_pos hd₁ hd₂
  have he₁ : poissonKernel k w = (1-w.im^2)/(1+2*w.im*Real.sin k+w.im^2) := by
    simp [poisson_components, him]
  have he₂ : poissonKernel (-k) w = (1-w.im^2)/(1-2*w.im*Real.sin k+w.im^2) := by
    simp [poisson_components, him, sub_eq_add_neg]
  rw [he₁, he₂, hden]
  rw [div_add_div _ _ hd₁.ne' hd₂.ne', div_div]
  apply (div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hd₁.ne' hd₂.ne') (by norm_num))
    (mul_ne_zero hd₁.ne' hd₂.ne')).mpr
  ring


/-- Appendix B.4: the paired kernel depends only on cos(2k), hence has period π. -/
lemma paired_poisson_pi (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) (him : w.re = 0) :
    (poissonKernel (k+Real.pi) w+poissonKernel (-(k+Real.pi)) w)/2 =
      (poissonKernel k w+poissonKernel (-k) w)/2 := by
  rw [paired_poisson_formula _ _ hw him,paired_poisson_formula _ _ hw him]
  rw [show 2*(k+Real.pi) = 2*k+2*Real.pi by ring,Real.cos_add_two_pi]

lemma poisson_continuous {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (k : ℝ) :
    Continuous (fun v => poissonKernel k (Γ.w v)) := by
  apply (continuous_const.sub (Γ.continuous.norm.pow 2)).div
    ((continuous_const.sub Γ.continuous).norm.pow 2)
  intro v
  apply pow_ne_zero 2
  apply norm_ne_zero_iff.mpr
  intro he
  have hw : Γ.w v = phase (-k) := (sub_eq_zero.mp he).symm
  have hd := Γ.disk v
  simpa [hw,phase,Complex.norm_exp] using hd

/-- Appendix B.4 invokes the paired kernel of Corollary 3.4 to
remove all odd harmonics. First obtain the scan's half-period. -/
lemma odd_scan_half_period (f : Flux) (hq : Odd f.q) (t : ℝ) (ht : |t| < 4) :
    ∀ k : ℝ, R f (k+Real.pi) t = R f k t := by
  by_cases ht0 : t = 0
  · subst t
    -- Proposition 5.3: the forward-link calibration gives the constant
    -- zero-level scan, hence its half-period, including both stops.
    simp [ProveSite.calibrated_zero_scan]
  have hx : 0 < |t/4| := abs_pos.mpr (div_ne_zero ht0 (by norm_num))
  have hx1 : |t/4| < 1 := by rw [abs_div]; norm_num; linarith
  obtain ⟨Γ⟩ := input_rotation_interface.1 f (t/4) hx hx1
  have hP (k : ℝ) : R f k t = (2*Real.pi)⁻¹ *
      ∫ v in (0:ℝ)..Γ.T, poissonKernel k (Γ.w v) := by
    have hscale : 4*(t/4) = t := by ring
    simpa only [hscale,poissonKernel] using Γ.poisson k
  have hp (k : ℝ) : R f k t = (2*Real.pi)⁻¹ *
      ∫ v in (0:ℝ)..Γ.T,
        (poissonKernel k (Γ.w v)+poissonKernel (-k) (Γ.w v))/2 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      ((poisson_continuous Γ k).intervalIntegrable (μ := volume) 0 Γ.T)
      ((poisson_continuous Γ (-k)).intervalIntegrable (μ := volume) 0 Γ.T)]
    rw [← mul_div_assoc,mul_add,← hP,← hP,prop7.even_k f k t ht]
    ring
  intro k
  rw [hp (k+Real.pi),hp k]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  exact paired_poisson_pi k (Γ.w v) (Γ.disk v) (Γ.odd_imaginary hq v)

theorem odd_layers (f : Flux) (hq : Odd f.q) (ℓ : ℤ) (hℓ : Odd ℓ)
    (t : ℝ) (ht : |t| < 4) : B f ℓ t = 0 := by
  have hp : Function.Periodic
      (fun k : ℝ => phase (-(ℓ:ℝ)*k)*(R f k t:ℂ)) (2*Real.pi) := by
    intro k
    dsimp only
    have hc := LayerProofs.character_periodic ℓ k
    dsimp only at hc
    rw [hc,prop7.periodic f k t ht]
  have hi := hp.intervalIntegral_add_eq Real.pi 0
  have hs := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 2*Real.pi)
    (fun k : ℝ => phase (-(ℓ:ℝ)*k)*(R f k t:ℂ)) Real.pi
  simp only [zero_add] at hi hs
  rw [show 2*Real.pi+Real.pi = Real.pi+2*Real.pi by ring] at hs
  rw [← hs] at hi
  simp_rw [LayerProofs.character_shift_pi,odd_scan_half_period f hq t ht,
    hℓ.neg_one_zpow, mul_neg_one,neg_mul,intervalIntegral.integral_neg] at hi
  have hz : (∫ k in (0:ℝ)..2*Real.pi, phase (-((ℓ:ℝ)*k))*(R f k t:ℂ)) = 0 := by
    linear_combination -hi/2
  simp [B,hz]

end HarperSquare.MainSteps
