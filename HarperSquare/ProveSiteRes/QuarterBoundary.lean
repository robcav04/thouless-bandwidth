import HarperSquare.ProveSiteRes.QuarterGreen
import HarperSquare.EllipticTools

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

/-- A.1 Step 2: the upper boundary of a principal square root, on both
real half axes. This formula also includes the crossing point itself. -/
theorem upper_sqrt_real_limit (u : ℝ) :
    Tendsto (fun y : ℝ => Complex.sqrt ((u:ℂ)+Complex.I*y))
      (𝓝[>] (0:ℝ)) (𝓝 ((Real.sqrt u:ℂ)+Complex.I*(Real.sqrt (-u):ℂ))) := by
  let F : ℝ → ℂ := fun y =>
    (Real.sqrt ((‖(u:ℂ)+Complex.I*y‖+u)/2):ℂ)+
      Complex.I*(Real.sqrt ((‖(u:ℂ)+Complex.I*y‖-u)/2):ℂ)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hzero : F 0 = (Real.sqrt u:ℂ)+Complex.I*(Real.sqrt (-u):ℂ) := by
    dsimp [F]
    simp only [Complex.ofReal_zero,mul_zero,add_zero,Complex.norm_real,Real.norm_eq_abs]
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
      have hz : (u+u)/2 = u := by ring
      simp [hz,Real.sqrt_eq_zero'.mpr (neg_nonpos.mpr hu)]
    · rw [abs_of_neg (lt_of_not_ge hu)]
      have hz : (-u-u)/2 = -u := by ring
      simp [hz,Real.sqrt_eq_zero'.mpr (le_of_not_ge hu)]
  have he : (fun y : ℝ => Complex.sqrt ((u:ℂ)+Complex.I*y)) =ᶠ[𝓝[>] (0:ℝ)] F := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Complex.sqrt_eq_real_add_ite]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,mul_zero,mul_one,zero_add,
      ite_eq_left (show 0 ≤ y from hy.le),one_mul,Complex.add_re,
      Complex.mul_re,zero_mul,sub_zero,add_zero,F]
    ring
  rw [← hzero]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' he.symm

def quarterMajorant (t φ : ℝ) : ℝ :=
  (Real.sqrt |t^2-16*Real.cos φ^2|)⁻¹

theorem quarter_majorant_reflect (t : ℝ) (ht : t ≠ 0) (φ : ℝ) :
    quarterMajorant t φ = |t|⁻¹*ellipticAbs (4/t) (Real.pi/2-φ) := by
  have he : |t^2-16*Real.cos φ^2| = t^2*|1-(4/t)^2*Real.cos φ^2| := by
    have hf : t^2-16*Real.cos φ^2 = t^2*(1-(4/t)^2*Real.cos φ^2) := by
      field_simp
      <;> ring
    rw [hf,abs_mul,abs_of_nonneg (sq_nonneg t)]
  rw [quarterMajorant,he,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,
    mul_inv_rev,ellipticAbs,Real.sin_pi_div_two_sub]
  ring

theorem quarter_majorant_integrable (t : ℝ) (ht : 0 < |t|) (ht4 : |t| < 4) :
    IntervalIntegrable (quarterMajorant t) volume 0 (Real.pi/2) := by
  have ht0 : t ≠ 0 := abs_pos.mp ht
  have hm : |4/t| ≠ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hh : 1 < 4/|t| := (one_lt_div ht).mpr ht4
    exact hh.ne'
  have hi := (elliptic_abs_integrable (4/t) hm).comp_sub_left (Real.pi/2)
  have he : Real.pi/2-Real.pi/2 = (0:ℝ) := sub_self _
  simp only [sub_zero,he] at hi
  have hi' := hi.symm.const_mul |t|⁻¹
  exact hi'.congr (fun φ _ => (quarter_majorant_reflect t ht0 φ).symm)

/-- The bound printed in A.1 Step 2: each real part is bounded by the
modulus of its upper-half-plane translate; the square-root singularity
at the unique crossing is integrable. -/
theorem quarter_kernel_majorant (t y φ : ℝ) (h : t^2-16*Real.cos φ^2 ≠ 0) :
    ‖quarterKernel ((t:ℂ)+Complex.I*y) φ‖ ≤ quarterMajorant t φ := by
  have ha : |t-4*Real.cos φ| ≤ ‖((t:ℂ)+Complex.I*y)-(4*Real.cos φ:ℝ)‖ := by
    simpa only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      using Complex.abs_re_le_norm (((t:ℂ)+Complex.I*y)-(4*Real.cos φ:ℝ))
  have hb : |t+4*Real.cos φ| ≤ ‖((t:ℂ)+Complex.I*y)+(4*Real.cos φ:ℝ)‖ := by
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      using Complex.abs_re_le_norm (((t:ℂ)+Complex.I*y)+(4*Real.cos φ:ℝ))
  have he : |t^2-16*Real.cos φ^2| = |t-4*Real.cos φ| * |t+4*Real.cos φ| := by
    rw [← abs_mul]
    congr 1
    ring
  rw [quarterKernel,norm_inv,norm_mul,complex_sqrt_norm,complex_sqrt_norm,
    ← Real.sqrt_mul (norm_nonneg _),quarterMajorant]
  apply inv_anti₀ (Real.sqrt_pos.mpr (abs_pos.mpr h))
  apply Real.sqrt_le_sqrt
  rw [he]
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)

theorem quarter_crossing_ae (t : ℝ) (ht : 0 < |t|) (ht4 : |t| < 4) :
    ∀ᵐ φ ∂volume.restrict (Ioc (0:ℝ) (Real.pi/2)), t^2-16*Real.cos φ^2 ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hn : ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.arccos (|t|/4) := by apply ae_iff.mpr; simp
  filter_upwards [hn] with φ hφ hmem he
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hmem.1,Real.pi_pos],hmem.2⟩
  have hcos : Real.cos φ = |t|/4 := by nlinarith [sq_abs t]
  apply hφ
  rw [← hcos,Real.arccos_cos hmem.1.le (by linarith [hmem.2,Real.pi_pos])]

theorem sqrt_real_explicit (u : ℝ) : Complex.sqrt (u:ℂ) =
    (Real.sqrt u:ℂ)+Complex.I*(Real.sqrt (-u):ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.ofReal_im,le_refl,ite_true,one_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.ofReal_re]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have he : (u+u)/2 = u := by ring
    simp [he,Real.sqrt_eq_zero'.mpr (neg_nonpos.mpr hu)]
  · rw [abs_of_neg (lt_of_not_ge hu)]
    have he : (-u-u)/2 = -u := by ring
    simp [he,Real.sqrt_eq_zero'.mpr (le_of_not_ge hu)]
    ring

theorem real_root_product_inverse (u v : ℝ) (hu : u ≠ 0) (hv : 0 < v) :
    (Complex.sqrt (u:ℂ)*Complex.sqrt (v:ℂ))⁻¹ =
      ((Real.sqrt (u*v))⁻¹:ℝ)-Complex.I*((Real.sqrt (-(u*v)))⁻¹:ℝ) := by
  rw [sqrt_real_explicit u,sqrt_real_explicit v]
  rw [Real.sqrt_eq_zero'.mpr (neg_nonpos.mpr hv.le)]
  simp only [Complex.ofReal_zero,mul_zero,add_zero]
  rcases lt_or_gt_of_ne hu with hu | hu
  · rw [Real.sqrt_eq_zero'.mpr hu.le,
      Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonpos_of_nonneg hu.le hv.le)]
    simp only [Complex.ofReal_zero,zero_add,inv_zero,zero_sub]
    rw [show -(u*v) = (-u)*v by ring,Real.sqrt_mul (neg_nonneg.mpr hu.le)]
    push_cast
    simp only [mul_inv_rev,Complex.inv_I]
    ring
  · rw [Real.sqrt_eq_zero'.mpr (neg_nonpos.mpr hu.le),
      Real.sqrt_eq_zero'.mpr (neg_nonpos.mpr (mul_nonneg hu.le hv.le)),
      Real.sqrt_mul hu.le]
    push_cast
    simp

theorem quarter_kernel_positive_limit (t φ : ℝ) (ht : 0 < t)
    (hc : 0 ≤ Real.cos φ) (h : t^2-16*Real.cos φ^2 ≠ 0) :
    Tendsto (fun y : ℝ => quarterKernel ((t:ℂ)+Complex.I*y) φ)
      (𝓝[>] (0:ℝ))
      (𝓝 (((Real.sqrt (t^2-16*Real.cos φ^2))⁻¹:ℝ)-
        Complex.I*((Real.sqrt (16*Real.cos φ^2-t^2))⁻¹:ℝ))) := by
  have ha : t-4*Real.cos φ ≠ 0 := by intro he; apply h; nlinarith
  have hb : 0 < t+4*Real.cos φ := by positivity
  have hl := (upper_sqrt_real_limit (t-4*Real.cos φ)).mul
    (upper_sqrt_real_limit (t+4*Real.cos φ))
  rw [← sqrt_real_explicit,← sqrt_real_explicit] at hl
  have hn : Complex.sqrt ((t-4*Real.cos φ:ℝ):ℂ)*
      Complex.sqrt ((t+4*Real.cos φ:ℝ):ℂ) ≠ 0 :=
    mul_ne_zero (complex_sqrt_ne_zero _ (by exact_mod_cast ha))
      (complex_sqrt_ne_zero _ (by exact_mod_cast hb.ne'))
  have hh := hl.inv₀ hn
  rw [real_root_product_inverse _ _ ha hb,
    show (t-4*Real.cos φ)*(t+4*Real.cos φ) = t^2-16*Real.cos φ^2 by ring,
    show -(t^2-16*Real.cos φ^2) = 16*Real.cos φ^2-t^2 by ring] at hh
  convert hh using 1
  funext y
  simp only [quarterKernel,Complex.ofReal_sub,Complex.ofReal_add]
  congr 3 <;> ring

def boundaryQuarter (t φ : ℝ) : ℂ :=
  ((Real.sqrt (t^2-16*Real.cos φ^2))⁻¹:ℝ)-
    Complex.I*((Real.sqrt (16*Real.cos φ^2-t^2))⁻¹:ℝ)

/-- A.1 Step 2: dominated convergence through the simple arc crossing.
The two real integrands in the answer select the two arcs because the
real square root and its inverse vanish on negative arguments. -/
theorem free_green_positive_boundary_integral (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    Tendsto (fun y : ℝ => freeGreen ((t:ℂ)+Complex.I*y)) (𝓝[>] (0:ℝ))
      (𝓝 ((2/Real.pi:ℂ)*(∫ φ in (0:ℝ)..Real.pi/2, boundaryQuarter t φ))) := by
  let μ := volume.restrict (Ioc (0:ℝ) (Real.pi/2))
  have habs : 0 < |t| := by rwa [abs_of_pos ht]
  have habs4 : |t| < 4 := by rwa [abs_of_pos ht]
  have hm : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (quarterKernel ((t:ℂ)+Complex.I*y)) μ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (quarterKernel_continuous _ (by simpa using hy)).aestronglyMeasurable
  have hb : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ φ ∂μ,
      ‖quarterKernel ((t:ℂ)+Complex.I*y) φ‖ ≤ quarterMajorant t φ := by
    apply Eventually.of_forall
    intro y
    filter_upwards [quarter_crossing_ae t habs habs4] with φ hφ
    exact quarter_kernel_majorant t y φ hφ
  have hi : Integrable (quarterMajorant t) μ :=
    (quarter_majorant_integrable t habs habs4).1
  have hp : ∀ᵐ φ ∂μ, Tendsto (fun y : ℝ => quarterKernel ((t:ℂ)+Complex.I*y) φ)
      (𝓝[>] (0:ℝ)) (𝓝 (boundaryQuarter t φ)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hcross := quarter_crossing_ae t habs habs4
    rw [ae_restrict_iff' measurableSet_Ioc] at hcross
    filter_upwards [hcross] with φ hφ hmem
    exact quarter_kernel_positive_limit t φ ht
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmem.1,Real.pi_pos],hmem.2⟩) (hφ hmem)
  have hl := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (quarterMajorant t) hm hb hi hp
  have hl' := hl.const_mul (2/Real.pi:ℂ)
  simp only [μ,← intervalIntegral.integral_of_le Real.pi_div_two_pos.le] at hl'
  apply hl'.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (free_green_quadrant _ (by simpa using hy)).symm

end HarperSquare.ProveSiteRes
