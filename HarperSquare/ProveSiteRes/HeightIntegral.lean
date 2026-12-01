import HarperSquare.ProveSiteRes.HeightAngular
import HarperSquare.FoldProofs.ReferenceProfile

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem height_angle_average (t : ℝ) :
    height t = ∫ φ : ℝ, growth (t-2*Real.cos φ) ∂angleLaw := by
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2*Real.pi),smul_eq_mul,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  have hh := periodic_phase_average (fun φ => growth (t-2*Real.cos φ))
    (growth_continuous.comp (by fun_prop))
    (by intro φ; dsimp only; rw [Real.cos_add_two_pi]) 1 (by decide)
  simp only [Nat.cast_one,one_mul] at hh
  exact congrArg ((2*Real.pi)⁻¹ * ·) hh.symm

theorem angular_growth_integrable (t : ℝ) :
    Integrable (fun φ => growth (t-2*Real.cos φ)) angleLaw := by
  apply Integrable.smul_measure
    ((growth_continuous.comp (by fun_prop)).intervalIntegrable (μ := volume) 0 (2*Real.pi)).1
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- A.2 Step 2: integrate the nonnegative threshold derivative first
in s. Tonelli supplies integrability on the product and interchanges
the two integrals. The east-angle boundary calculation identifies the
inner average with the printed real part M(s/4)/4. -/
theorem height_integral (t : ℝ) (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    height t = ∫ s in (0:ℝ)..t, M (s/4)/4 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) t)
  let F : ℝ × ℝ → ℝ := fun p => thresholdDerivative p.2 (2*Real.cos p.1)
  have hm : Measurable F := by
    dsimp [F]
    exact thresholdDerivative_measurable.comp
      (show Measurable (fun p : ℝ × ℝ => (p.2,2*Real.cos p.1)) from by fun_prop)
  have hprimitive (φ : ℝ) := growth_threshold_primitive (2*Real.cos φ) t
    (by linarith [Real.neg_one_le_cos φ]) (by linarith [Real.cos_le_one φ]) ht
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := thresholdDerivative_nonnegative _ _
  have hFi : Integrable F (angleLaw.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun φ => (hprimitive φ).1.1)
    · have he (φ : ℝ) : (∫ s : ℝ, ‖F (φ,s)‖ ∂μ) = growth (t-2*Real.cos φ) := by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg _)]
        exact (intervalIntegral.integral_of_le ht).symm.trans (hprimitive φ).2
      simp_rw [he]
      exact angular_growth_integrable t
  calc
    height t = ∫ φ : ℝ, (∫ s : ℝ, F (φ,s) ∂μ) ∂angleLaw := by
      rw [height_angle_average]
      apply integral_congr_ae
      exact Eventually.of_forall (fun φ => by
        exact ((intervalIntegral.integral_of_le ht).symm.trans (hprimitive φ).2).symm)
    _ = ∫ s : ℝ, (∫ φ : ℝ, F (φ,s) ∂angleLaw) ∂μ := integral_integral_swap hFi
    _ = ∫ s in (0:ℝ)..t, M (s/4)/4 := by
      rw [intervalIntegral.integral_of_le ht]
      apply integral_congr_ae
      have htip : ∀ᵐ s : ℝ ∂volume, s ≠ 4 := by apply ae_iff.mpr; simp
      change ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0:ℝ) t),
        (∫ φ : ℝ, thresholdDerivative s (2*Real.cos φ) ∂angleLaw) = M (s/4)/4
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [htip] with s hs hmem
      exact angular_threshold_mean s hmem.1 (lt_of_le_of_ne (hmem.2.trans ht4) hs)

end HarperSquare.ProveSiteRes
