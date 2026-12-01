import HarperSquare.ProveResults.RateIntegrals

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

/-- Step 5: the interior exponential is integrated against the disk
Jacobian; on each tip strip the weighted bound cancels its vanishing
factor. The indicator is just the two-region split written as a majorant. -/
lemma rate_integral_estimate (C : ℝ) (hC : 0 < C)
    (hM : ∀ d : ℝ, |d| < 1 → M (diskLevel d) ≤ C*(1-Real.log (1-|d|)))
    (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊) :
    (∫ x in (-1:ℝ)..1, |g f x-M x|) ≤
      (8*rateInteriorConstant*(C+1)+8*(4*rateInteriorConstant*(C+1)+6*C))*
        rateLog N/(N:ℝ)^2 := by
  let A := rateInteriorConstant
  let K := 4*A*(C+1)+6*C
  let ε := K*rateLog N/(N:ℝ)
  let H : ℝ → ℝ := fun d =>
    4*A*C*rateLog N*((1-|d|)*Real.exp (-(N:ℝ)*(1-|d|))) +
      4*A*(N:ℝ)⁻¹^2*(1-|d|) + 4*ε*tipIndicator N (1-|d|)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL := rateLog_one_le N (by omega)
  have hLp : 0 < rateLog N := by linarith
  have hA : 0 < A := rateInteriorConstant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hmaj : ∀ d ∈ band,
      diskJacobian d*|g f (diskLevel d)-M (diskLevel d)| ≤ H d := by
    intro d hd
    have habs : |d| < 1 := abs_lt.mpr hd
    have hs : 0 < 1-|d| := by linarith
    have hs1 : 1-|d| ≤ 1 := by linarith [abs_nonneg d]
    have hj := (diskLevel_scales d habs).2.2.2.2
    have hw := (diskLevel_scales d habs).2.1
    have ht0 : 0 ≤ tipIndicator N (1-|d|) := by
      simp only [tipIndicator,Set.indicator]
      split_ifs <;> norm_num
    by_cases hcut : (N:ℝ)⁻¹ ≤ 1-|d|
    · have he := rate_interior_error f N hN hfloor d habs hcut
      have hlog : 1-Real.log (1-|d|) ≤ rateLog N := by
        have hh := Real.log_le_log (inv_pos.mpr hn) hcut
        rw [Real.log_inv] at hh
        dsimp [rateLog]
        linarith
      have hm : M (diskLevel d) ≤ C*rateLog N :=
        (hM d habs).trans (mul_le_mul_of_nonneg_left hlog hC.le)
      have he' : |g f (diskLevel d)-M (diskLevel d)| ≤
          A*(Real.exp (-(N:ℝ)*(1-|d|))*(C*rateLog N)+(N:ℝ)⁻¹^2) := by
        apply he.trans
        gcongr
      calc
        _ ≤ (4*(1-|d|))*(A*(Real.exp (-(N:ℝ)*(1-|d|))*(C*rateLog N)+(N:ℝ)⁻¹^2)) :=
          mul_le_mul hj he' (abs_nonneg _) (by positivity)
        _ ≤ H d := by
          dsimp [H]
          have hh : 0 ≤ 4*ε*tipIndicator N (1-|d|) := by positivity
          nlinarith
    · have ht : tipIndicator N (1-|d|) = 1 := by
        unfold tipIndicator
        rw [indicator_of_mem (show 1-|d| ∈ Ioo 0 (N:ℝ)⁻¹ from ⟨hs,lt_of_not_ge hcut⟩)]
      have he := rate_weighted_diameter C hC hM f N hN hfloor d habs
      change Real.sqrt (1-(diskLevel d)^2)*|g f (diskLevel d)-M (diskLevel d)| ≤ ε at he
      calc
        _ ≤ 4*(1-|d|)*|g f (diskLevel d)-M (diskLevel d)| :=
          mul_le_mul_of_nonneg_right hj (abs_nonneg _)
        _ ≤ 4*(Real.sqrt (1-(diskLevel d)^2)*|g f (diskLevel d)-M (diskLevel d)|) := by
          nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg (g f (diskLevel d)-M (diskLevel d)))]
        _ ≤ 4*ε := mul_le_mul_of_nonneg_left he (by norm_num)
        _ ≤ H d := by
          dsimp [H]
          rw [ht,mul_one]
          apply le_add_of_nonneg_left
          positivity
  have hExp : IntegrableOn (fun d : ℝ => (1-|d|)*Real.exp (-(N:ℝ)*(1-|d|))) band := by
    exact ((by fun_prop : Continuous (fun d : ℝ =>
      (1-|d|)*Real.exp (-(N:ℝ)*(1-|d|)))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hS : IntegrableOn (fun d : ℝ => 1-|d|) band :=
    ((continuous_const.sub continuous_abs).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hTip := (tipIndicator_integrable N).mono_set
    (show band ⊆ closedBand from Ioo_subset_Icc_self)
  have hH : IntegrableOn H band :=
    ((hExp.const_mul _).add (hS.const_mul _)).add (hTip.const_mul _)
  have hSi : (∫ d in band, (1-|d|)) = 1 := by
    rw [boundary_distance_integral (fun s : ℝ => s)
      ((continuous_const.sub continuous_abs).intervalIntegrable _ _)]
    norm_num [integral_id]
  have hHi : (∫ d in band, H d) ≤ (8*A*(C+1)+8*K)*rateLog N/(N:ℝ)^2 := by
    dsimp only [H]
    rw [integral_add
      (f := fun d : ℝ => 4*A*C*rateLog N*((1-|d|)*Real.exp (-(N:ℝ)*(1-|d|))) +
        4*A*(N:ℝ)⁻¹^2*(1-|d|))
      (g := fun d : ℝ => 4*ε*tipIndicator N (1-|d|))
      ((hExp.const_mul (4*A*C*rateLog N)).add (hS.const_mul (4*A*(N:ℝ)⁻¹^2)))
      (hTip.const_mul (4*ε)),
      integral_add
        (f := fun d : ℝ => 4*A*C*rateLog N*((1-|d|)*Real.exp (-(N:ℝ)*(1-|d|))))
        (g := fun d : ℝ => 4*A*(N:ℝ)⁻¹^2*(1-|d|))
        (hExp.const_mul (4*A*C*rateLog N)) (hS.const_mul (4*A*(N:ℝ)⁻¹^2)), integral_const_mul,
      integral_const_mul, integral_const_mul, hSi, tipIndicator_integral N hN]
    have he := boundary_exponential_integral N (by omega)
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*A*C*rateLog N by positivity)
    dsimp [ε]
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*A*(N:ℝ)⁻¹^2 by positivity)
    have heq : (8*A*(C+1)+8*K)*rateLog N/(N:ℝ)^2 =
        8*A*C*rateLog N*(N:ℝ)⁻¹^2 + 8*A*rateLog N*(N:ℝ)⁻¹^2 +
          8*K*rateLog N*(N:ℝ)⁻¹^2 := by rw [div_eq_mul_inv, inv_pow]; ring
    rw [heq]
    have hnn : 0 ≤ 4*A*rateLog N*(N:ℝ)⁻¹^2 := by positivity
    simp only [div_eq_mul_inv, ← inv_pow] at *
    nlinarith
  rw [(disk_error_integral f).2]
  exact (integral_mono_ae (disk_error_integral f).1 hH
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd; exact hmaj d hd)).trans hHi

lemma rate_window_integral_bound (f : Flux) (a b : ℝ)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |4*(∫ x in a..b, g f x)-4*(∫ x in a..b, M x)| ≤
      4*(∫ x in (-1:ℝ)..1, |g f x-M x|) := by
  have hs : uIcc a b ⊆ uIcc (-1:ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx
    exact ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hg := (density_intervalIntegrable f).mono_set hs
  have hm := reference_intervalIntegrable.mono_set hs
  have hE := hg.sub hm
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4), ← intervalIntegral.integral_sub hg hm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∫ x in a..b, |g f x-M x| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      apply setIntegral_mono_set
      · exact ((density_intervalIntegrable f).sub reference_intervalIntegrable).abs.1
      · exact ae_of_all _ (fun _ => abs_nonneg _)
      · exact ae_of_all _ (fun x hx => ⟨by linarith [hx.1],hx.2.trans hb⟩)

end HarperSquare.ProveResults
