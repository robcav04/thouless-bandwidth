import HarperSquare.ProveSiteRes.SimpleCrossings
import HarperSquare.ProveSiteRes.FreeSymmetry
import HarperSquare.ProveSiteRes.FreeAtoms
import HarperSquare.ProveSiteRes.FourierMoments

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def eastRadicand (t φ : ℝ) : ℝ := (t-2*Real.cos φ)^2-4
def eastMajorant (t φ : ℝ) : ℝ := (Real.sqrt |eastRadicand t φ|)⁻¹
def eastKernel (z : ℂ) (φ : ℝ) : ℂ :=
  (Complex.sqrt ((z-(2*Real.cos φ:ℝ))-2)*
    Complex.sqrt ((z-(2*Real.cos φ:ℝ))+2))⁻¹
def eastBoundary (t φ : ℝ) : ℂ :=
  ((Real.sqrt (eastRadicand t φ))⁻¹:ℝ)-
    Complex.I*((Real.sqrt (-eastRadicand t φ))⁻¹:ℝ)

theorem east_crossing_simple (t φ : ℝ) (ht : 0 < t) (ht4 : t < 4)
    (hz : eastRadicand t φ = 0) :
    HasDerivAt (eastRadicand t) (8*Real.sin φ) φ ∧ 8*Real.sin φ ≠ 0 := by
  have hv : t-2*Real.cos φ = 2 := by
    dsimp [eastRadicand] at hz
    have hlow : -2 < t-2*Real.cos φ := by linarith [Real.cos_le_one φ]
    nlinarith
  have hc : -1 < Real.cos φ ∧ Real.cos φ < 1 := by constructor <;> linarith
  have hsin : Real.sin φ ≠ 0 := by
    intro hs
    have hh := Real.sin_sq_add_cos_sq φ
    rw [hs,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
    nlinarith [mul_pos (by linarith : 0 < 1-Real.cos φ) (by linarith : 0 < 1+Real.cos φ)]
  refine ⟨?_,mul_ne_zero (by norm_num) hsin⟩
  have hd := (((Real.hasDerivAt_cos φ).const_mul 2).const_sub t).pow 2 |>.sub_const 4
  change HasDerivAt (eastRadicand t) _ φ at hd
  convert hd using 1 <;> norm_num [hv] <;> ring

/-- A.2 Step 2: v+2≥t>0 and every zero of v²−4 is a simple cosine
crossing. Local inverse-square-root bounds give an integrable majorant
on the compact angular interval. -/
theorem east_majorant_integrable (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    IntervalIntegrable (eastMajorant t) volume 0 (2*Real.pi) := by
  have hF : Continuous (eastRadicand t) := by unfold eastRadicand; fun_prop
  have hloc : LocallyIntegrable (eastMajorant t) := by
    intro φ
    by_cases hz : eastRadicand t φ = 0
    · exact simple_zero_inverse_sqrt_integrable hF.measurable hz
        (east_crossing_simple t φ ht ht4 hz).1 (east_crossing_simple t φ ht ht4 hz).2
    · let U : Set ℝ := {φ | eastRadicand t φ ≠ 0}
      have hU : IsOpen U := isOpen_ne_fun hF continuous_const
      have hc : ContinuousOn (eastMajorant t) U := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro u hu
        exact (Real.sqrt_pos.mpr (abs_pos.mpr hu)).ne'
      have hh := hc.integrableAt_nhdsWithin (μ := volume) hU.measurableSet hz
      rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at hh
  exact (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem east_crossing_ae (t : ℝ) (ht : 0 < t) :
    ∀ᵐ φ : ℝ ∂volume, eastRadicand t φ ≠ 0 := by
  have hcos := (cosine_fibre_countable ((t-2)/2)).measure_zero (μ := volume)
  rw [ae_iff]
  apply measure_mono_null (t := {φ | Real.cos φ = (t-2)/2}) _ hcos
  intro φ hφ
  have hlow : -2 < t-2*Real.cos φ := by linarith [Real.cos_le_one φ]
  change ¬¬(t-2*Real.cos φ)^2-4 = 0 at hφ
  have hz := not_not.mp hφ
  have hv : t-2*Real.cos φ = 2 := by nlinarith [hz]
  dsimp
  linarith

theorem east_kernel_majorant (t y φ : ℝ) (h : eastRadicand t φ ≠ 0) :
    ‖eastKernel ((t:ℂ)+Complex.I*y) φ‖ ≤ eastMajorant t φ := by
  have ha : |t-2*Real.cos φ-2| ≤ ‖(((t:ℂ)+Complex.I*y)-(2*Real.cos φ:ℝ))-2‖ := by
    have he : ((((t:ℂ)+Complex.I*y)-(2*Real.cos φ:ℝ))-2).re = t-2*Real.cos φ-2 := by
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      norm_num
    rw [← he]
    exact Complex.abs_re_le_norm _
  have hb : |t-2*Real.cos φ+2| ≤ ‖(((t:ℂ)+Complex.I*y)-(2*Real.cos φ:ℝ))+2‖ := by
    have he : ((((t:ℂ)+Complex.I*y)-(2*Real.cos φ:ℝ))+2).re = t-2*Real.cos φ+2 := by
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      norm_num
    rw [← he]
    exact Complex.abs_re_le_norm _
  have he : |eastRadicand t φ| = |t-2*Real.cos φ-2| * |t-2*Real.cos φ+2| := by
    rw [← abs_mul]
    congr 1
    dsimp [eastRadicand]
    ring
  rw [eastKernel,norm_inv,norm_mul,complex_sqrt_norm,complex_sqrt_norm,
    ← Real.sqrt_mul (norm_nonneg _),eastMajorant]
  apply inv_anti₀ (Real.sqrt_pos.mpr (abs_pos.mpr h))
  apply Real.sqrt_le_sqrt
  rw [he]
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)

theorem east_kernel_boundary (t φ : ℝ) (ht : 0 < t) (h : eastRadicand t φ ≠ 0) :
    Tendsto (fun y : ℝ => eastKernel ((t:ℂ)+Complex.I*y) φ)
      (𝓝[>] (0:ℝ)) (𝓝 (eastBoundary t φ)) := by
  have ha : t-2*Real.cos φ-2 ≠ 0 := by intro he; apply h; dsimp [eastRadicand]; nlinarith
  have hb : 0 < t-2*Real.cos φ+2 := by linarith [Real.cos_le_one φ]
  have hl := (upper_sqrt_real_limit (t-2*Real.cos φ-2)).mul
    (upper_sqrt_real_limit (t-2*Real.cos φ+2))
  rw [← sqrt_real_explicit,← sqrt_real_explicit] at hl
  have hn : Complex.sqrt ((t-2*Real.cos φ-2:ℝ):ℂ)*
      Complex.sqrt ((t-2*Real.cos φ+2:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero (complex_sqrt_ne_zero _ (by exact_mod_cast ha))
      (complex_sqrt_ne_zero _ (by exact_mod_cast hb.ne'))
  have hh := hl.inv₀ hn
  rw [real_root_product_inverse _ _ ha hb,
    show (t-2*Real.cos φ-2)*(t-2*Real.cos φ+2) = eastRadicand t φ by
      dsimp [eastRadicand]; ring] at hh
  change Tendsto _ _ (𝓝 (eastBoundary t φ)) at hh
  convert hh using 1
  funext y
  simp only [eastKernel,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 3 <;> ring

theorem east_boundary_real (t φ : ℝ) (ht : 0 ≤ t) :
    (eastBoundary t φ).re = thresholdDerivative t (2*Real.cos φ) := by
  have hlow : -2 ≤ t-2*Real.cos φ := by linarith [Real.cos_le_one φ]
  simp only [eastBoundary,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
  unfold thresholdDerivative
  split_ifs with hg
  · rfl
  · have hn : eastRadicand t φ ≤ 0 := by dsimp [eastRadicand]; nlinarith
    rw [Real.sqrt_eq_zero'.mpr hn,inv_zero]

theorem eastKernel_continuous (z : ℂ) (hz : 0 < z.im) : Continuous (eastKernel z) := by
  have ha := upper_shift_sqrt_continuous z hz (fun φ => -2*Real.cos φ-2) (by fun_prop)
  have hb := upper_shift_sqrt_continuous z hz (fun φ => -2*Real.cos φ+2) (by fun_prop)
  have he (φ : ℝ) : z+((-2*Real.cos φ-2:ℝ):ℂ) = z-(2*Real.cos φ:ℝ)-2 := by
    push_cast; ring
  have he' (φ : ℝ) : z+((-2*Real.cos φ+2:ℝ):ℂ) = z-(2*Real.cos φ:ℝ)+2 := by
    push_cast; ring
  simp_rw [he] at ha
  simp_rw [he'] at hb
  apply (ha.mul hb).inv₀
  intro φ
  apply mul_ne_zero <;> apply complex_sqrt_ne_zero <;> intro h
  · have hi := congrArg Complex.im h
    simp at hi
    exact hz.ne' hi
  · have hi := congrArg Complex.im h
    simp at hi
    exact hz.ne' hi

/-- A.2 Step 2: dominated upper boundary of the east-angle integral.
The positive real boundary selects exactly the growing-root region;
(A.1) identifies its normalized average with M(t/4)/4. -/
theorem angular_threshold_mean (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    (∫ φ : ℝ, thresholdDerivative t (2*Real.cos φ) ∂angleLaw) = M (t/4)/4 := by
  have hcross : ∀ᵐ φ : ℝ ∂angleLaw, eastRadicand t φ ≠ 0 :=
    Measure.ae_smul_measure (ae_restrict_of_ae (east_crossing_ae t ht)) _
  have hi : Integrable (eastMajorant t) angleLaw := by
    apply Integrable.smul_measure (east_majorant_integrable t ht ht4).1
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hm : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (fun φ => (eastKernel ((t:ℂ)+Complex.I*y) φ).re) angleLaw := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Complex.continuous_re.comp
      (eastKernel_continuous _ (by simpa using hy))).aestronglyMeasurable
  have hb : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ φ ∂angleLaw,
      ‖(eastKernel ((t:ℂ)+Complex.I*y) φ).re‖ ≤ eastMajorant t φ := by
    apply Eventually.of_forall
    intro y
    filter_upwards [hcross] with φ hφ
    exact (Complex.abs_re_le_norm _).trans (east_kernel_majorant t y φ hφ)
  have hp : ∀ᵐ φ ∂angleLaw,
      Tendsto (fun y : ℝ => (eastKernel ((t:ℂ)+Complex.I*y) φ).re)
        (𝓝[>] (0:ℝ)) (𝓝 (thresholdDerivative t (2*Real.cos φ))) := by
    filter_upwards [hcross] with φ hφ
    simpa only [Function.comp_def,east_boundary_real t φ ht.le] using
      (Complex.continuous_re.tendsto _).comp (east_kernel_boundary t φ ht hφ)
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := angleLaw)
    (eastMajorant t) hm hb hi hp
  have he : (fun y : ℝ => (freeGreen ((t:ℂ)+Complex.I*y)).re) =ᶠ[𝓝[>] (0:ℝ)]
      fun y => ∫ φ : ℝ, (eastKernel ((t:ℂ)+Complex.I*y) φ).re ∂angleLaw := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hz : 0 < (((t:ℂ)+Complex.I*y):ℂ).im := by simpa using hy
    have hki := angle_continuous_integrable _ (eastKernel_continuous _ hz)
    have hh : (∫ φ : ℝ, eastKernel ((t:ℂ)+Complex.I*y) φ ∂angleLaw).re =
        ∫ φ : ℝ, (eastKernel ((t:ℂ)+Complex.I*y) φ).re ∂angleLaw := (integral_re hki).symm
    rw [free_green_east_angle _ hz,← angle_integral]
    exact hh
  have hprinted := (Complex.continuous_re.tendsto _).comp
    (free_green_positive_boundary t ht ht4)
  have hprinted' : Tendsto (fun y : ℝ => (freeGreen ((t:ℂ)+Complex.I*y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (M (t/4)/4)) := by
    simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] using hprinted
  exact tendsto_nhds_unique (hl.congr' he.symm) hprinted'

end HarperSquare.ProveSiteRes
