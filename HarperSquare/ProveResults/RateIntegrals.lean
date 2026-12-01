import HarperSquare.ProveResults.RateEdge

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def diskJacobian (d : ℝ) : ℝ := 2*(1-d^2)/(1+d^2)^2

/-- Step 5: the level-disk change of variables, including integrability. -/
lemma disk_error_integral (f : Flux) :
    IntegrableOn (fun d => diskJacobian d*|g f (diskLevel d)-M (diskLevel d)|) band ∧
    (∫ x in (-1:ℝ)..1, |g f x-M x|) =
      ∫ d in band, diskJacobian d*|g f (diskLevel d)-M (diskLevel d)| := by
  have hi : IntegrableOn (fun x => |g f x-M x|) band :=
    ((density_integrable_open_band f).sub reference_integrable_open_band).abs
  have hd (d : ℝ) (_ : d ∈ band) :
      HasDerivWithinAt diskLevel (diskJacobian d) band d :=
    (diskLevel_hasDerivAt d).hasDerivWithinAt
  have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    diskLevel_injective (fun x => |g f x-M x|))
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    diskLevel_injective (fun x => |g f x-M x|)
  rw [diskLevel_image] at hh he
  have hpos (d : ℝ) (hd : d ∈ band) : 0 < diskJacobian d :=
    (diskLevel_scales d (abs_lt.mpr hd)).2.2.2.1
  have hae : (fun d => |diskJacobian d| • |g f (diskLevel d)-M (diskLevel d)|) =ᵐ[volume.restrict band]
      (fun d => diskJacobian d*|g f (diskLevel d)-M (diskLevel d)|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd
    rw [abs_of_pos (hpos d hd), smul_eq_mul]
  refine ⟨(hh.mp hi).congr hae,?_⟩
  rw [← integral_band_eq]
  exact he.trans (integral_congr_ae hae)

lemma boundary_distance_integral (H : ℝ → ℝ)
    (hi : IntervalIntegrable (fun d => H (1-|d|)) volume (-1) 1) :
    (∫ d in band, H (1-|d|)) = 2*(∫ s in (0:ℝ)..1, H s) := by
  have hi₁ : IntervalIntegrable (fun d => H (1-|d|)) volume (-1) 0 := hi.mono_set (by
    simp only [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx; exact ⟨hx.1,by linarith [hx.2]⟩)
  have hi₂ : IntervalIntegrable (fun d => H (1-|d|)) volume 0 1 := hi.mono_set (by
    simp only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx; exact ⟨by linarith [hx.1],hx.2⟩)
  have hpos : (∫ d in (0:ℝ)..1, H (1-|d|)) = ∫ s in (0:ℝ)..1, H s := by
    calc
      _ = ∫ d in (0:ℝ)..1, H (1-d) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro d hd
        change H (1-|d|) = H (1-d)
        rw [abs_of_nonneg hd.1.le]
      _ = _ := by simpa using intervalIntegral.integral_comp_sub_left H (a := 0) (b := 1) 1
  have hneg : (∫ d in (-1:ℝ)..0, H (1-|d|)) = ∫ d in (0:ℝ)..1, H (1-|d|) := by
    have hh := intervalIntegral.integral_comp_neg (fun d => H (1-|d|)) (a := (0:ℝ)) (b := 1)
    simpa only [abs_neg, neg_zero] using hh.symm
  rw [integral_band_eq, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hneg,hpos]
  ring

lemma boundary_exponential_integral (N : ℕ) (hN : 1 ≤ N) :
    (∫ d in band, (1-|d|)*Real.exp (-(N:ℝ)*(1-|d|))) ≤ 2*(N:ℝ)⁻¹^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [boundary_distance_integral (fun s => s*Real.exp (-(N:ℝ)*s))
    ((by fun_prop : Continuous (fun d : ℝ => (1-|d|)*Real.exp (-(N:ℝ)*(1-|d|)))).intervalIntegrable _ _)]
  have hp (s : ℝ) : HasDerivAt
      (fun t : ℝ => -((t/(N:ℝ))+(N:ℝ)⁻¹^2)*Real.exp (-(N:ℝ)*t))
      (s*Real.exp (-(N:ℝ)*s)) s := by
    have hh := (((hasDerivAt_id s).div_const (N:ℝ)).add_const ((N:ℝ)⁻¹^2)).neg.mul
      (((hasDerivAt_id s).const_mul (-(N:ℝ))).exp)
    convert hh using 1
    · funext t
      rfl
    · dsimp
      simp only [neg_mul]
      field_simp [hn.ne'] <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => hp s)
    ((by fun_prop : Continuous (fun s : ℝ => s*Real.exp (-(N:ℝ)*s))).intervalIntegrable _ _)
  simp only [neg_mul] at *
  simp only [zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add, neg_neg] at he
  rw [he]
  have hh : 0 ≤ (1/(N:ℝ)+(N:ℝ)⁻¹^2)*Real.exp (-(N:ℝ)) := by positivity
  nlinarith

def tipIndicator (N : ℕ) (s : ℝ) : ℝ := (Ioo 0 (N:ℝ)⁻¹).indicator (fun _ => 1) s

lemma tipIndicator_integrable (N : ℕ) :
    IntegrableOn (fun d : ℝ => tipIndicator N (1-|d|)) closedBand := by
  letI : IsFiniteMeasure (volume.restrict closedBand) := ⟨by simp [closedBand]⟩
  have hm : Measurable (fun d : ℝ => tipIndicator N (1-|d|)) :=
    (measurable_const.indicator measurableSet_Ioo).comp (continuous_const.sub continuous_abs).measurable
  apply (integrable_const (μ := volume.restrict closedBand) (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with d
  simp only [tipIndicator, indicator]
  split_ifs <;> norm_num

lemma tipIndicator_integral (N : ℕ) (hN : 2 ≤ N) :
    (∫ d in band, tipIndicator N (1-|d|)) = 2/(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr
    (tipIndicator_integrable N)
  rw [boundary_distance_integral (tipIndicator N) hi]
  have hs : Ioo (0:ℝ) (N:ℝ)⁻¹ ⊆ Ioc 0 1 := by
    intro s hs
    exact ⟨hs.1,hs.2.le.trans (inv_le_one_of_one_le₀ hn1)⟩
  have he : (∫ s in (0:ℝ)..1, tipIndicator N s) = (N:ℝ)⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    unfold tipIndicator
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hs, integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hn.le), smul_eq_mul, mul_one]
  rw [he]
  ring

end HarperSquare.ProveResults

