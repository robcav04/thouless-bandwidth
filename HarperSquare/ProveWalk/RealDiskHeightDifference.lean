import HarperSquare.ProveWalk.DiskHerglotzHeight

/-! Proposition 7.3 Step 3: subtract the two stopped
readouts on the real disk diameter. Their difference is the positive-time
average of 4r/(1-r^2), whose strict sign detects the orbit's side. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma real_disk_height_difference (r : ℝ → ℝ) (hc : Continuous r) (T : ℝ)
    (hd : ∀ v, |r v| < 1) (g₀ gπ : ℝ)
    (hplus : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+(r v:ℂ))/(1-(r v:ℂ))) = (g₀:ℂ))
    (hminus : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-(r v:ℂ))/(1+(r v:ℂ))) = (gπ:ℂ)) :
    (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, 4*r v/(1-r v^2)) = g₀-gπ := by
  have hdplus (v : ℝ) : (1:ℂ)+(r v:ℂ) ≠ 0 := by
    have hv := (abs_lt.mp (hd v)).1
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith
  have hdminus (v : ℝ) : (1:ℂ)-(r v:ℂ) ≠ 0 := by
    have hv := (abs_lt.mp (hd v)).2
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith
  have hcC : Continuous (fun v => (r v:ℂ)) := Complex.continuous_ofReal.comp hc
  have hIp : IntervalIntegrable (fun v => (1+(r v:ℂ))/(1-(r v:ℂ))) volume 0 T :=
    ((continuous_const.add hcC).div (continuous_const.sub hcC) hdminus).intervalIntegrable _ _
  have hIm : IntervalIntegrable (fun v => (1-(r v:ℂ))/(1+(r v:ℂ))) volume 0 T :=
    ((continuous_const.sub hcC).div (continuous_const.add hcC) hdplus).intervalIntegrable _ _
  have he : (fun v => (1+(r v:ℂ))/(1-(r v:ℂ))-(1-(r v:ℂ))/(1+(r v:ℂ))) =
      (fun v => Complex.ofReal (4*r v/(1-r v^2))) := by
    funext v
    have hden : (1:ℂ)-(r v:ℂ)^2 ≠ 0 := by
      have hfactor : (1:ℂ)-(r v:ℂ)^2 = (1-(r v:ℂ))*(1+(r v:ℂ)) := by ring
      rw [hfactor]
      exact mul_ne_zero (hdminus v) (hdplus v)
    push_cast
    field_simp [hdminus v,hdplus v,hden]
    <;> ring
  have hsub := congrArg₂ (fun a b : ℂ => a-b) hplus hminus
  rw [← mul_sub,← intervalIntegral.integral_sub hIp hIm,he,intervalIntegral.integral_ofReal] at hsub
  let α : ℝ := (2*Real.pi)⁻¹
  have hα : (2*Real.pi:ℂ)⁻¹ = (α:ℂ) := by dsimp [α]; push_cast; rfl
  rw [hα] at hsub
  have hr := congrArg Complex.re hsub
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re] using hr

end HarperSquare.ProveWalk
