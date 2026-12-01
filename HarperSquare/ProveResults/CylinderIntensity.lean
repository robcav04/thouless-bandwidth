import HarperSquare.ProveResults.CylinderSections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def cylinderIntensity (f : Flux) (t k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|Real.sin k|⁻¹) * angularSection f t (rapidity k)

lemma rapidity_mirror (k : ℝ) : rapidity (2*Real.pi-k) = -rapidity k := by
  unfold rapidity
  rw [show (2*Real.pi-k)/2 = Real.pi-k/2 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

lemma cylinderIntensity_mirror (f : Flux) (t k : ℝ) :
    cylinderIntensity f t (2*Real.pi-k) = cylinderIntensity f t k := by
  have hs : Real.sin (2*Real.pi-k) = -Real.sin k := by
    rw [Real.sin_sub]
    norm_num
  rw [cylinderIntensity, hs, abs_neg, rapidity_mirror, angularSection_neg]
  rfl

lemma lintegral_Ioc_eq_Ioo (h : ℝ → ℝ≥0∞) (a b : ℝ) :
    (∫⁻ x in Ioc a b, h x) = ∫⁻ x in Ioo a b, h x := by
  rw [Measure.restrict_congr_set (show Ioc a b =ᵐ[volume] Ioo a b from Ioo_ae_eq_Ioc.symm)]

/-- Proposition B.2: both half cylinders have the same area. -/
lemma full_cylinder_intensity (f : Flux) (t : ℝ) :
    (∫⁻ k in Ioc 0 (2*Real.pi), cylinderIntensity f t k) =
      cylinderStripVolume f t + cylinderStripVolume f t := by
  have hmirror : (fun k : ℝ => 2*Real.pi-k) '' Ioo 0 Real.pi = Ioo Real.pi (2*Real.pi) := by
    ext y
    constructor
    · rintro ⟨k,hk,rfl⟩
      constructor <;> linarith [hk.1,hk.2]
    · intro hy
      refine ⟨2*Real.pi-y,⟨?_,?_⟩,?_⟩ <;> linarith [hy.1,hy.2]
  have hneg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 Real.pi)
    (f := fun k : ℝ => 2*Real.pi-k) (f' := fun _ => (-1:ℝ)) measurableSet_Ioo
    (fun k _ => by simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      ((hasDerivAt_const k (2*Real.pi)).sub (hasDerivAt_id k)).hasDerivWithinAt)
    (by intro a ha b hb he; linarith) (cylinderIntensity f t)
  rw [hmirror] at hneg
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, cylinderIntensity_mirror] at hneg
  have hu : Ioc (0:ℝ) (2*Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2*Real.pi) := by
    ext k
    simp only [mem_union, mem_Ioc]
    constructor
    · intro hk
      rcases le_total k Real.pi with h | h
      · exact Or.inl ⟨hk.1,h⟩
      · by_cases he : k = Real.pi
        · subst k; exact Or.inl ⟨Real.pi_pos,le_rfl⟩
        · exact Or.inr ⟨lt_of_le_of_ne h (Ne.symm he),hk.2⟩
    · rintro (hk|hk) <;> constructor <;> linarith [hk.1,hk.2,Real.pi_pos]
  have hd : Disjoint (Ioc (0:ℝ) Real.pi) (Ioc Real.pi (2*Real.pi)) := by
    apply disjoint_left.mpr
    intro k hk hkk
    linarith [hk.2,hkk.1]
  rw [hu, lintegral_union measurableSet_Ioc hd,
    lintegral_Ioc_eq_Ioo, lintegral_Ioc_eq_Ioo, hneg]
  rw [cylinderStripVolume_momentum]
  rfl

lemma real_trace_norm (f : Flux) (u θ : ℝ) :
    ‖D f u (phase θ)‖ = |(D f u (phase θ)).re| := by
  have hi := prop6a_trace_real f u (phase θ) (by simp [phase, Complex.norm_exp])
  have he : D f u (phase θ) = ((D f u (phase θ)).re:ℂ) := by
    apply Complex.ext <;> simp [hi]
  calc
    _ = ‖((D f u (phase θ)).re:ℂ)‖ := congrArg norm he
    _ = _ := by simp

lemma scanAt_symmetric_window (f : Flux) (k t : ℝ) :
    scanAt f k (Icc (-t/4) (t/4)) =
      ENNReal.ofReal (f.q/2) * cylinderIntensity f t k := by
  have hm : Measurable (fun θ : ℝ => (D f (rapidity k) (phase θ)).re/4) := by
    have hp : Measurable phase := (by unfold phase; fun_prop : Continuous phase).measurable
    have ha : Measurable (fun θ : ℝ => (((rapidity k:ℝ):ℂ),phase θ)) :=
      (measurable_const : Measurable (fun _ : ℝ => ((rapidity k:ℝ):ℂ))).prodMk hp
    have hc := (D_measurable f).comp ha
    change Measurable (fun θ : ℝ => D f (rapidity k) (phase θ)) at hc
    exact (Complex.continuous_re.measurable.comp hc).div_const 4
  rw [scanAt, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hm measurableSet_Icc, Measure.restrict_apply (hm measurableSet_Icc),
    cylinderIntensity, angularSection_real]
  have hs : (fun θ : ℝ => (D f (rapidity k) (phase θ)).re/4) ⁻¹' Icc (-t/4) (t/4) ∩
      Ioc 0 (2*Real.pi) = {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ ‖D f (rapidity k) (phase θ)‖ ≤ t} := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_setOf_eq]
    rw [real_trace_norm]
    simp only [abs_le]
    constructor
    · rintro ⟨h,hθ⟩
      exact ⟨hθ,⟨by linarith [h.1],by linarith [h.2]⟩⟩
    · rintro ⟨hθ,h⟩
      exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,hθ⟩
  rw [hs]
  have hc : ENNReal.ofReal ((f.q:ℝ)/(2*|Real.sin k|)) =
      ENNReal.ofReal ((f.q:ℝ)/2) * ENNReal.ofReal (|Real.sin k|⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hc, mul_assoc]

/-- The cylinder marginal in B.2 before inserting the reference mean. -/
lemma cylinderScan_symmetric_window (f : Flux) (t : ℝ) :
    cylinderScan f (Icc (-t/4) (t/4)) =
      ((ENNReal.ofReal (2*Real.pi))⁻¹ * ENNReal.ofReal ((f.q:ℝ)/2)) *
        (cylinderStripVolume f t + cylinderStripVolume f t) := by
  change Measure.bind FoldProofs.momentumMeasure (FoldProofs.phaseScan f)
    (Icc (-t/4) (t/4)) = _
  rw [Measure.bind_apply measurableSet_Icc (FoldProofs.phaseScan_measurable f).aemeasurable]
  change (∫⁻ k, scanAt f k (Icc (-t/4) (t/4)) ∂FoldProofs.momentumMeasure) = _
  simp_rw [scanAt_symmetric_window]
  rw [FoldProofs.momentumMeasure, lintegral_smul_measure,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul,
    full_cylinder_intensity]
  ring

end HarperSquare.ProveResults

