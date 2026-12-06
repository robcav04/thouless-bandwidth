import HarperSquare.FoldProofs.MomentKernels

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

def lowerRamp (t : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 ((t-x)*((n:ℝ)+1)))

theorem lowerRamp_continuous (t : ℝ) (n : ℕ) : Continuous (lowerRamp t n) := by
  unfold lowerRamp
  fun_prop

theorem lowerRamp_bound (t : ℝ) (n : ℕ) (x : ℝ) : ‖lowerRamp t n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) (le_max_left _ _))]
  exact min_le_left _ _

theorem lowerRamp_tendsto (t x : ℝ) :
    Tendsto (fun n => lowerRamp t n x) atTop (𝓝 ((Iio t).indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hx : x<t
  · rw [indicator_of_mem (show x ∈ Iio t from hx)]
    have ht : Tendsto (fun n : ℕ => (t-x)*((n:ℝ)+1)) atTop atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hx) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    simp only [lowerRamp,max_eq_right (by linarith : 0 ≤ (t-x)*((n:ℝ)+1)),min_eq_left hn]
  · rw [indicator_of_notMem (show x ∉ Iio t from hx)]
    have he : ∀ n : ℕ, lowerRamp t n x=0 := by
      intro n
      have hnonpos : (t-x)*((n:ℝ)+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp [lowerRamp,max_eq_left hnonpos]
    simp_rw [he]
    exact tendsto_const_nhds

theorem lowerRamp_integral_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun n => ∫ x, lowerRamp t n x ∂μ) atTop (𝓝 ((μ (Iio t)).toReal)) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1:ℝ))
    (fun n => (lowerRamp_continuous t n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => lowerRamp_bound t n x)
    (Eventually.of_forall fun x => lowerRamp_tendsto t x)
  simpa only [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] using hh

theorem measurable_measure_of_moments {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)] (hs : ∀ a, μ a closedBandᶜ=0)
    (hm : ∀ n : ℕ, Measurable (fun a => ∫ x, x^n ∂μ a)) : Measurable μ := by
  apply Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio
  · rintro s ⟨t,rfl⟩
    have hreal : Measurable (fun a => (μ a (Iio t)).toReal) :=
      measurable_of_tendsto_metrizable
        (fun n => measurable_continuous_integral_of_moments μ hs hm _ (lowerRamp_continuous t n))
        (tendsto_pi_nhds.mpr (fun a => lowerRamp_integral_tendsto (μ a) t))
    have he : (fun a => μ a (Iio t))=(fun a => ENNReal.ofReal ((μ a (Iio t)).toReal)) := by
      funext a
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [he]
    exact hreal.ennreal_ofReal
  · have he : (fun a => μ a univ)=(fun a => ENNReal.ofReal (∫ x, x^0 ∂μ a)) := by
      funext a
      simp only [pow_zero,integral_const,smul_eq_mul,mul_one,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [he]
    exact (hm 0).ennreal_ofReal

end HarperSquare.FoldProofs
