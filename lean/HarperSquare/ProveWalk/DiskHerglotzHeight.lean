import HarperSquare.ProveWalk.DiskGeometricAverage

/-! Proposition 7.3 Step 3: real Fourier moments identify
the two stopped Herglotz integrals with their real Poisson integrals. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma disk_herglotz_average_eq (w : ℝ → ℂ) (hc : Continuous w) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ v, ‖w v‖ < 1)
    (hm : ∀ n : ℕ, ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, w v^n)).im = 0) :
    (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+w v)/(1-w v)) =
      (((2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖1-w v‖^2):ℝ):ℂ) := by
  have hden (v : ℝ) : 1-w v ≠ 0 := by
    intro he
    have hw := hd v
    rw [← sub_eq_zero.mp he,norm_one] at hw
    exact (lt_irrefl 1) hw
  have hIc : IntervalIntegrable (fun v => (1+w v)/(1-w v)) volume 0 T :=
    ((continuous_const.add hc).div (continuous_const.sub hc) hden).intervalIntegrable _ _
  have hpoint (v : ℝ) : ((1+w v)/(1-w v)).re = (1-‖w v‖^2)/‖1-w v‖^2 := by
    have he := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w v)) 1
    simpa only [poissonKernel,herglotzRieszKernel,Function.comp_apply,sub_zero,norm_one,one_pow] using he.symm
  have hRe : (∫ v in (0:ℝ)..T, (1+w v)/(1-w v)).re =
      ∫ v in (0:ℝ)..T, ((1+w v)/(1-w v)).re := by
    simpa only using! (intervalIntegral.intervalIntegral_re hIc).symm
  have hIm := disk_herglotz_average_im_zero w hc T hT hd hm
  let α : ℝ := (2*Real.pi)⁻¹
  have hα : (2*Real.pi:ℂ)⁻¹ = (α:ℂ) := by dsimp [α]; push_cast; rfl
  apply Complex.ext
  · rw [hα]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [hRe]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    exact hpoint v
  · simpa only [Complex.ofReal_im] using hIm

lemma disk_negative_moments_real (w : ℝ → ℂ) (T : ℝ)
    (hm : ∀ n : ℕ, ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, w v^n)).im = 0) :
    ∀ n : ℕ, ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (-w v)^n)).im = 0 := by
  intro n
  have he : (fun v => (-w v)^n) = (fun v => Complex.ofReal ((-1:ℝ)^n)*w v^n) := by
    funext v
    push_cast
    rw [← mul_pow,neg_one_mul]
  rw [he,intervalIntegral.integral_const_mul]
  have hfactor : (2*Real.pi:ℂ)⁻¹*(Complex.ofReal ((-1:ℝ)^n)*(∫ v in (0:ℝ)..T, w v^n)) =
      Complex.ofReal ((-1:ℝ)^n)*((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, w v^n)) := by ring
  rw [hfactor]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hm,mul_zero]

end HarperSquare.ProveWalk
