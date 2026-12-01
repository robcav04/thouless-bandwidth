import HarperSquare.ProveResults.ScanBias

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def samplingRepresentative (k : Circle) : ℝ :=
  (AddCircle.equivIoc (2*Real.pi) 0 k).val

lemma samplingRepresentative_measurable : Measurable samplingRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2*Real.pi) 0).measurable

lemma samplingRepresentative_coe (k : Circle) : (samplingRepresentative k : Circle) = k :=
  AddCircle.coe_equivIoc

def samplingLift (ν : Measure Circle) : Measure ℝ := Measure.map samplingRepresentative ν

instance samplingLift_probability (ν : Measure Circle) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (samplingLift ν) :=
  ⟨by rw [samplingLift, Measure.map_apply samplingRepresentative_measurable MeasurableSet.univ]; simp⟩

lemma samplingLift_supported (ν : Measure Circle) :
    ∀ᵐ k ∂samplingLift ν, k ∈ Icc 0 (2*Real.pi) := by
  change ∀ᵐ k ∂Measure.map samplingRepresentative ν, 0 ≤ k ∧ k ≤ 2*Real.pi
  rw [ae_map_iff samplingRepresentative_measurable.aemeasurable measurableSet_Icc]
  filter_upwards with k
  have hk := (AddCircle.equivIoc (2*Real.pi) 0 k).property
  exact ⟨hk.1.le, by simpa only [zero_add, samplingRepresentative] using hk.2⟩

lemma samplingLift_integral (ν : Measure Circle) (F : C(Circle,ℂ)) :
    (∫ k, F (k : Circle) ∂samplingLift ν) = ∫ k, F k ∂ν := by
  rw [samplingLift]
  have hm : AEStronglyMeasurable (fun k : ℝ => F (k : Circle))
      (Measure.map samplingRepresentative ν) :=
    (F.continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable
  rw [integral_map samplingRepresentative_measurable.aemeasurable hm]
  simp only [samplingRepresentative_coe]

lemma supported_continuous_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (F : ℝ → ℂ) (hF : Continuous F) :
    Integrable F μ := by
  have hi := hF.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := a) (b := b))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- B.4, coefficient extraction under a fixed sampling measure. The compact
representative interval gives the uniform derivative bound needed to pass
each Taylor coefficient under the integral. -/
lemma samplingJet_integral_hasDerivAt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ)
    (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (F : ℝ × ℝ → ℂ)
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (t : ℝ) (ht : |t| < 2) :
    HasDerivAt (fun v => ∫ k, LayerProofs.levelJet F n (k,v) ∂μ)
      (∫ k, LayerProofs.levelJet F (n+1) (k,t) ∂μ) t := by
  have hc : ContinuousOn (LayerProofs.levelJet F (n+1)) (Icc a b ×ˢ Icc (-2:ℝ) 2) := by
    intro p hp
    exact (LayerProofs.levelJet_analytic hF _ p (by
      rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2])).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hint := supported_continuous_integrable μ a b hs _
    (LayerProofs.levelJet_continuous_k hF n t (ht.trans (by norm_num)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v k => LayerProofs.levelJet F n (k,v))
    (F' := fun v k => LayerProofs.levelJet F (n+1) (k,v))
    (μ := μ) (bound := fun _ => C) (s := Ioo (-2:ℝ) 2)
    (isOpen_Ioo.mem_nhds (abs_lt.mp ht))
    (by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with v hv
      exact (LayerProofs.levelJet_continuous_k hF n v (by
        rw [abs_lt]; constructor <;> linarith [hv.1,hv.2])).aestronglyMeasurable)
    hint
    (LayerProofs.levelJet_continuous_k hF (n+1) t (ht.trans (by norm_num))).aestronglyMeasurable
    (by
      filter_upwards [hs] with k hk
      intro v hv
      exact hC (k,v) ⟨hk,⟨hv.1.le,hv.2.le⟩⟩)
    (integrable_const C)
    (by
      filter_upwards with k
      intro v hv
      exact LayerProofs.levelJet_hasDerivAt hF n k v (by
        rw [abs_lt]; constructor <;> linarith [hv.1,hv.2]))).2

lemma sampling_iteratedDeriv_integral
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ)
    (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (F : ℝ × ℝ → ℂ)
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (t : ℝ) (ht : |t| < 2) :
    iteratedDeriv n (fun v => ∫ k, F (k,v) ∂μ) t =
      ∫ k, iteratedDeriv n (fun v => F (k,v)) t ∂μ := by
  have hj : ∀ n t, |t| < 2 →
      iteratedDeriv n (fun v => ∫ k, F (k,v) ∂μ) t =
        ∫ k, LayerProofs.levelJet F n (k,t) ∂μ := by
    intro n
    induction n with
    | zero => intro t ht; rfl
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv n (fun v => ∫ k, F (k,v) ∂μ) =ᶠ[𝓝 t]
          (fun v => ∫ k, LayerProofs.levelJet F n (k,v) ∂μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with v hv
        exact ih v (abs_lt.mpr hv)
      rw [he.deriv_eq]
      exact (samplingJet_integral_hasDerivAt μ a b hs F hF n t ht).deriv
  rw [hj n t ht]
  apply integral_congr_ae
  filter_upwards with k
  exact LayerProofs.levelJet_eq_iteratedDeriv hF n k t (ht.trans (by norm_num))

end HarperSquare.ProveResults
