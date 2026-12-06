import HarperSquare.ProveResults.CylinderIntensity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

/-- B.2's on-band marginal, from the momentum mean by Tonelli; the
individual boundary levels are null, including the two tips. -/
lemma cylinderScan_closedBand (f : Flux) :
    (cylinderScan f).restrict closedBand = (densityMeasure M).restrict closedBand := by
  let E : Set ℝ := {-1,1}
  have hE₁ : cylinderScan f E = 0 := by
    change cylinderScan f ({-1} ∪ {1}) = 0
    exact le_antisymm ((measure_union_le _ _).trans_eq (by
      rw [prop2_cylinder_level_null,prop2_cylinder_level_null,add_zero])) bot_le
  have hE₂ : densityMeasure wholeProfile E = 0 :=
    withDensity_absolutelyContinuous volume _ ((Set.toFinite E).measure_zero volume)
  have hE : (cylinderScan f).restrict E = (densityMeasure wholeProfile).restrict E := by
    rw [Measure.restrict_eq_zero.mpr hE₁, Measure.restrict_eq_zero.mpr hE₂]
  have hc := Measure.restrict_union_congr.mpr ⟨prop2_cylinder_band_identity f,hE⟩
  have hs : band ∪ E = closedBand := by
    ext x
    simp only [E,band,closedBand,mem_union,mem_Ioo,mem_insert_iff,mem_singleton_iff,mem_Icc]
    constructor
    · rintro (hx|hx)
      · exact ⟨hx.1.le,hx.2.le⟩
      · rcases hx with rfl|rfl <;> constructor <;> norm_num
    · intro hx
      by_cases h₁ : x = -1
      · exact Or.inr (Or.inl h₁)
      by_cases h₂ : x = 1
      · exact Or.inr (Or.inr h₂)
      exact Or.inl ⟨lt_of_le_of_ne hx.1 (Ne.symm h₁),lt_of_le_of_ne hx.2 h₂⟩
  rw [hs] at hc
  rw [hc]
  unfold densityMeasure closedBand
  rw [restrict_withDensity measurableSet_Icc, restrict_withDensity measurableSet_Icc]
  apply withDensity_congr_ae
  filter_upwards [volume_closedBand_ae_band] with x hx
  simp only [wholeProfile, if_pos (abs_lt.mpr hx)]

lemma cylinderScan_window (f : Flux) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 4) :
    cylinderScan f (Icc (-t/4) (t/4)) =
      ENNReal.ofReal (∫ x in (-t/4)..t/4, M x) := by
  have hsub : Icc (-t/4) (t/4) ⊆ closedBand := by
    intro x hx
    constructor <;> linarith [ht.1,ht.2,hx.1,hx.2]
  have hc := congrArg (fun μ : Measure ℝ => μ (Icc (-t/4) (t/4))) (cylinderScan_closedBand f)
  rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hsub] at hc
  rw [hc, densityMeasure, withDensity_apply _ measurableSet_Icc]
  have hi : IntegrableOn M (Icc (-t/4) (t/4)) := reference_integrable_band.mono_measure (Measure.restrict_mono hsub le_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall reference_nonnegative)]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith : -t/4 ≤ t/4), integral_Icc_eq_integral_Ioc]

lemma cylinderArea_reference (f : Flux) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 4) :
    cylinderStripVolume f t ≠ ⊤ ∧
      (f.q:ℝ)*(cylinderStripVolume f t).toReal =
        2*Real.pi*(∫ x in (-t/4)..t/4, M x) := by
  have hc := cylinderScan_symmetric_window f t
  rw [cylinderScan_window f t ht] at hc
  have hq0 : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hq : 0 < (f.q:ℝ)/2 := by positivity
  have hπ : 0 < 2*Real.pi := by positivity
  have hcn : ((ENNReal.ofReal (2*Real.pi))⁻¹ * ENNReal.ofReal ((f.q:ℝ)/2)) ≠ 0 := by
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr hq).ne'
  have hV : cylinderStripVolume f t ≠ ⊤ := by
    intro htop
    rw [htop, top_add, ENNReal.mul_top hcn] at hc
    exact ENNReal.ofReal_ne_top hc
  refine ⟨hV,?_⟩
  have hre := congrArg ENNReal.toReal hc
  have hn : 0 ≤ ∫ x in (-t/4)..t/4, M x :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) reference_nonnegative
  simp only [ENNReal.toReal_ofReal hn, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_add hV hV] at hre
  field_simp [Real.pi_ne_zero] at hre
  simp only [neg_div] at *
  nlinarith

lemma mean_level_integral (f : Flux) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 4) :
    (∫ s in (-t)..t, B f 0 s) =
      (4:ℂ)*((∫ x in (-t/4)..t/4, M x):ℝ) := by
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (f := B f 0) (a := (-t/4)) (b := (t/4)) 4
  have hmean : (∫ x in (-t/4)..t/4, B f 0 (4*x)) =
      ∫ x in (-t/4)..t/4, (M x:ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    exact mean_interface.mean f x (by constructor <;> linarith [hx.1,hx.2,ht.2])
  norm_num only [show (4:ℝ)*(-t/4) = -t by ring, show (4:ℝ)*(t/4) = t by ring,
    Complex.real_smul, Complex.ofReal_ofNat] at hscale
  rw [hmean, intervalIntegral.integral_ofReal] at hscale
  exact hscale.symm

lemma cylinderArea_elliptic (f : Flux) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 4) :
    (f.q:ℝ)*(cylinderStripVolume f t).toReal =
      2*(∫ s in (0:ℝ)..t, K (s/4)) := by
  rw [(cylinderArea_reference f t ht).2]
  have hh := reference_scaled_integral t ht.1
  field_simp [Real.pi_ne_zero] at hh
  simp only [neg_div] at *
  nlinarith

lemma cylinderArea_total (f : Flux) :
    (f.q:ℝ)*(cylinderStripVolume f 4).toReal = 16*catalan := by
  have hh := (cylinderArea_reference f 4 (by norm_num)).2
  norm_num only [neg_div, div_self (by norm_num : (4:ℝ) ≠ 0)] at hh
  have hc := reference_band_integral
  unfold target at hc
  field_simp [Real.pi_ne_zero] at hc
  nlinarith

end HarperSquare.ProveResults

