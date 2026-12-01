import HarperSquare.ProveSiteRes.DensityPositive

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

instance density_null_singleton (h : ℝ → ℝ) : NullSingletonClass (densityMeasure h) := by
  constructor
  intro x
  rw [densityMeasure,withDensity_apply _ (measurableSet_singleton x)]
  simp

theorem local_interval_measure_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (a b : ℝ)
    (h : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → μ (Ioo c d) = ν (Ioo c d)) :
    μ.restrict (Ioo a b) = ν.restrict (Ioo a b) := by
  apply Measure.ext_of_Ioc
  intro c d hcd
  rw [← measure_congr (Ioo_ae_eq_Ioc (μ := μ.restrict (Ioo a b))),
    ← measure_congr (Ioo_ae_eq_Ioc (μ := ν.restrict (Ioo a b))),
    Measure.restrict_apply measurableSet_Ioo,Measure.restrict_apply measurableSet_Ioo]
  have he : Ioo c d ∩ Ioo a b = Ioo (max a c) (min b d) := by ext x; simp; tauto
  rw [he]
  by_cases hp : max a c < min b d
  · exact h _ _ (le_max_left _ _) hp (min_le_left _ _)
  · rw [Ioo_eq_empty_of_le (not_lt.mp hp)]
    simp

theorem free_density_continuousOn_positive : ContinuousOn freeDensity (Ioo (0:ℝ) 4) := by
  have hc : ContinuousOn (fun t : ℝ => K (Real.sqrt (1-(t/4)^2))/(2*Real.pi^2))
      (Ioo (0:ℝ) 4) := by
    intro t ht
    have hh : ContinuousAt (fun u : ℝ => K (Real.sqrt (1-(u/4)^2))) t :=
      (elliptic_continuousAt _ (complementary_modulus_lt_one t ht.1 ht.2)).comp
        (f := fun u : ℝ => Real.sqrt (1-(u/4)^2)) (x := t) (by fun_prop)
    exact (hh.div_const _).continuousWithinAt
  apply hc.congr
  intro t ht
  rw [freeDensity,if_pos (by simpa only [abs_of_pos ht.1] using ht.2)]

theorem free_positive_interval_measure (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4) :
    freeLaw (Ioo a b) = densityMeasure freeDensity (Ioo a b) := by
  haveI := free_probability
  have hc := free_density_continuousOn_positive.mono (show Icc a b ⊆ Ioo (0:ℝ) 4 from
    fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩)
  have hi : IntervalIntegrable freeDensity volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hii : IntegrableOn freeDensity (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hi
  have he := ofReal_integral_eq_lintegral_ofReal hii
    (Eventually.of_forall (fun t => free_density_nonnegative t))
  rw [densityMeasure,withDensity_apply _ measurableSet_Ioo,← he,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hab.le,
    ← free_positive_interval_mass a b ha hab hb,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Exhaust the regular positive half interval in Stieltjes inversion. -/
theorem free_positive_restriction : freeLaw.restrict (Ioo (0:ℝ) 4) =
    (densityMeasure freeDensity).restrict (Ioo (0:ℝ) 4) := by
  haveI := free_probability
  haveI : NullSingletonClass freeLaw := ⟨free_no_atoms⟩
  let U : ℕ → Set ℝ := fun n => Ioo ((1:ℝ)/(n+2)) (4-1/(n+2))
  have hU : Ioo (0:ℝ) 4 = ⋃ n : ℕ, U n := by
    ext x
    constructor
    · intro hx
      have hlim : Tendsto (fun n : ℕ => (1:ℝ)/(n+2)) atTop (𝓝 0) := by
        have hh := (tendsto_add_atTop_iff_nat 1).2
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h2 : (1:ℝ)+1 = 2 := by norm_num
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,h2] using hh
      obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (lt_min hx.1 (by linarith [hx.2] : 0<4-x)))).exists
      exact mem_iUnion.mpr ⟨n,⟨hn.trans_le (min_le_left _ _),
        by have hh := hn.trans_le (min_le_right x (4-x)); linarith⟩⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      have hp : (0:ℝ) < 1/((n:ℝ)+2) := by positivity
      exact ⟨hp.trans hn.1,by linarith [hn.2]⟩
  rw [hU,Measure.restrict_iUnion_congr]
  intro n
  apply local_interval_measure_eq
  intro c d hc hcd hd
  apply free_positive_interval_measure c d
  · exact (by positivity : (0:ℝ)<1/((n:ℝ)+2)).trans_le hc
  · exact hcd
  · linarith [show (0:ℝ)<1/((n:ℝ)+2) by positivity]

theorem free_density_even (t : ℝ) : freeDensity (-t) = freeDensity t := by
  simp only [freeDensity,abs_neg,neg_div,neg_sq]

theorem even_density_map_neg (h : ℝ → ℝ) (hm : Measurable h)
    (he : ∀ t : ℝ, h (-t) = h t) :
    Measure.map (fun x : ℝ => -x) (densityMeasure h) = densityMeasure h := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,densityMeasure,
    withDensity_apply _ ((show Measurable (fun x : ℝ => -x) from by fun_prop) hs),
    withDensity_apply _ hs]
  rw [← lintegral_indicator ((show Measurable (fun x : ℝ => -x) from by fun_prop) hs),
    ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x : ℝ, s.indicator (fun t => ENNReal.ofReal (h t)) (-x) := by
      apply lintegral_congr
      intro x
      by_cases hx : -x ∈ s <;> simp [indicator_apply,hx,he x]
    _ = ∫⁻ x : ℝ, s.indicator (fun t => ENNReal.ofReal (h t)) x
        ∂Measure.map (fun x : ℝ => -x) volume :=
      (lintegral_map (hm.ennreal_ofReal.indicator hs) (by fun_prop)).symm
    _ = _ := by rw [Measure.map_neg_eq_self volume]

theorem reflected_restriction_eq (μ ν : Measure ℝ)
    (hμ : Measure.map (fun x : ℝ => -x) μ = μ)
    (hν : Measure.map (fun x : ℝ => -x) ν = ν)
    (h : μ.restrict (Ioo (0:ℝ) 4) = ν.restrict (Ioo (0:ℝ) 4)) :
    μ.restrict (Ioo (-4:ℝ) 0) = ν.restrict (Ioo (-4:ℝ) 0) := by
  ext s hs
  have ht : MeasurableSet ((fun x : ℝ => -x) ⁻¹' s) := (show Measurable (fun x : ℝ => -x) from by fun_prop) hs
  have hh := congrArg (fun ρ : Measure ℝ => ρ ((fun x : ℝ => -x) ⁻¹' s)) h
  rw [Measure.restrict_apply ht,Measure.restrict_apply ht] at hh
  have he : ((fun x : ℝ => -x) ⁻¹' s) ∩ Ioo (0:ℝ) 4 =
      (fun x : ℝ => -x) ⁻¹' (s ∩ Ioo (-4:ℝ) 0) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨hx,ha,hb⟩ <;> exact ⟨hx,by linarith,by linarith⟩
  rw [he,← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ioo),
    ← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ioo),hμ,hν] at hh
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
  exact hh

theorem free_supported : freeLaw (Icc (-4:ℝ) 4)ᶜ = 0 := by
  rw [freeLaw,Measure.map_apply (by fun_prop) (by measurability)]
  have he : (fun p : ℝ × ℝ => 2*Real.cos p.1+2*Real.cos p.2) ⁻¹' (Icc (-4:ℝ) 4)ᶜ = ∅ := by
    ext p
    simp only [mem_preimage,mem_compl_iff,mem_Icc,mem_empty_iff_false,iff_false,not_not]
    constructor <;> linarith [Real.neg_one_le_cos p.1,Real.neg_one_le_cos p.2,
      Real.cos_le_one p.1,Real.cos_le_one p.2]
  rw [he,measure_empty]

theorem free_density_supported : densityMeasure freeDensity (Icc (-4:ℝ) 4)ᶜ = 0 := by
  rw [densityMeasure,withDensity_apply _ (by measurability)]
  apply (lintegral_congr_ae ?_).trans (lintegral_zero)
  change ∀ᵐ t ∂volume.restrict (Icc (-4:ℝ) 4)ᶜ, ENNReal.ofReal (freeDensity t) = 0
  rw [ae_restrict_iff' (isClosed_Icc.measurableSet.compl)]
  apply Eventually.of_forall
  intro t ht
  have hn : ¬ |t| < 4 := by
    intro hh
    exact ht (abs_le.mp hh.le)
  simp only [freeDensity,if_neg hn,ENNReal.ofReal_zero,Pi.zero_apply]

theorem supported_remove_three_points (μ : Measure ℝ) [NullSingletonClass μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) :
    μ ((Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4)ᶜ) = 0 := by
  have he : (Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4)ᶜ ⊆
      (Icc (-4:ℝ) 4)ᶜ ∪ ({-4,0,4}:Set ℝ) := by
    intro x hx
    simp only [mem_compl_iff,mem_union,mem_Ioo,mem_Icc,mem_insert_iff,mem_singleton_iff] at hx ⊢
    by_cases hi : -4 ≤ x ∧ x ≤ 4
    · right
      rcases eq_or_lt_of_le hi.1 with he | he
      · exact Or.inl he.symm
      rcases eq_or_lt_of_le hi.2 with he' | he'
      · exact Or.inr (Or.inr he')
      have hz : x = 0 := by by_contra hn; rcases lt_or_gt_of_ne hn with hn | hn <;> tauto
      exact Or.inr (Or.inl hz)
    · exact Or.inl hi
  apply measure_mono_null he
  apply measure_union_null hs
  have hf : ({-4,0,4}:Set ℝ).Finite := by simp
  exact hf.measure_zero μ

/-- A.1 Step 1 (Stieltjes inversion) and Step 2 (both arc values): the
Fourier site probability has exactly the complementary-modulus density. -/
theorem free_density_measure : freeLaw = densityMeasure freeDensity := by
  haveI : NullSingletonClass freeLaw := ⟨free_no_atoms⟩
  have hn := reflected_restriction_eq freeLaw (densityMeasure freeDensity)
    free_law_even (even_density_map_neg freeDensity free_density_measurable free_density_even)
    free_positive_restriction
  have hU : freeLaw.restrict (Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4) =
      (densityMeasure freeDensity).restrict (Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4) := by
    rw [Measure.restrict_union_congr]
    exact ⟨hn,free_positive_restriction⟩
  have hμ := supported_remove_three_points freeLaw free_supported
  have hν := supported_remove_three_points (densityMeasure freeDensity) free_density_supported
  have hmself : freeLaw.restrict (Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4) = freeLaw :=
    Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ x ∂freeLaw, x ∈ Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4 from mem_ae_iff.mpr hμ)
  have hnself : (densityMeasure freeDensity).restrict (Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4) =
      densityMeasure freeDensity := Measure.restrict_eq_self_of_ae_mem
        (show ∀ᵐ x ∂densityMeasure freeDensity, x ∈ Ioo (-4:ℝ) 0 ∪ Ioo (0:ℝ) 4 from mem_ae_iff.mpr hν)
  rw [hmself,hnself] at hU
  exact hU

end HarperSquare.ProveSiteRes
