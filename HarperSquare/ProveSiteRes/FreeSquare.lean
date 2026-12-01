import HarperSquare.ProveSiteRes.TangentEast
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

/-! These are definitionally the `SiteObjects` Fourier objects.
Keeping their literal expressions here lets the analytic helpers precede
`SiteObjects` in the import graph without changing its definitions. -/
def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))
def angleTorus : Measure (ℝ × ℝ) := angleLaw.prod angleLaw
def freeLaw : Measure ℝ :=
  Measure.map (fun a : ℝ × ℝ => 2*Real.cos a.1+2*Real.cos a.2) angleTorus
def freeGreen (z : ℂ) : ℂ := ∫ s : ℝ, (z-s)⁻¹ ∂freeLaw

instance angle_probability : IsProbabilityMeasure angleLaw := by
  constructor
  have hpos : 0 < 2*Real.pi := by positivity
  simp only [angleLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_Ioc,sub_zero,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

instance torus_probability : IsProbabilityMeasure angleTorus := by
  unfold angleTorus
  infer_instance

theorem free_probability : IsProbabilityMeasure freeLaw := by
  unfold freeLaw
  infer_instance

theorem angle_integral (F : ℝ → ℂ) : (∫ θ, F θ ∂angleLaw) =
    (2*Real.pi:ℂ)⁻¹*(∫ θ in (0:ℝ)..2*Real.pi, F θ) := by
  have hpos : 0 < 2*Real.pi := by positivity
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le,
    ← intervalIntegral.integral_of_le hpos.le,Complex.real_smul]
  push_cast
  rfl

theorem inverse_real_norm_bound (z : ℂ) (hz : 0 < z.im) (s : ℝ) :
    ‖(z-(s:ℂ))⁻¹‖ ≤ z.im⁻¹ := by
  have hn : z.im ≤ ‖z-(s:ℂ)‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.im_le_norm (z-(s:ℂ))
  rw [norm_inv]
  exact inv_anti₀ hz hn

theorem free_green_fourier (z : ℂ) (hz : 0 < z.im) : freeGreen z =
    ∫ a : ℝ × ℝ, (z-(2*Real.cos a.1+2*Real.cos a.2:ℝ))⁻¹ ∂angleTorus := by
  rw [freeGreen,freeLaw,integral_map (by fun_prop) (by fun_prop)]

/-- A.2 Step 2: integrate the east Fourier angle first, with the principal
square roots whose product is the asymptotic branch specified in the text. -/
theorem free_green_east_angle (z : ℂ) (hz : 0 < z.im) : freeGreen z =
    (2*Real.pi:ℂ)⁻¹ * ∫ φ in (0:ℝ)..2*Real.pi,
      (Complex.sqrt ((z-(2*Real.cos φ:ℝ))-2)*
        Complex.sqrt ((z-(2*Real.cos φ:ℝ))+2))⁻¹ := by
  let F : ℝ × ℝ → ℂ := fun a => (z-(2*Real.cos a.1+2*Real.cos a.2:ℝ))⁻¹
  have hi : Integrable F angleTorus := by
    refine (integrable_const (z.im⁻¹)).mono' (by dsimp [F]; fun_prop) ?_
    exact Eventually.of_forall (fun a => inverse_real_norm_bound z hz _)
  rw [free_green_fourier z hz]
  change (∫ a : ℝ × ℝ, F a ∂angleLaw.prod angleLaw) = _
  rw [integral_prod F hi]
  have hinner (φ : ℝ) : (∫ θ : ℝ, F (φ,θ) ∂angleLaw) =
      (Complex.sqrt ((z-(2*Real.cos φ:ℝ))-2)*
        Complex.sqrt ((z-(2*Real.cos φ:ℝ))+2))⁻¹ := by
    rw [angle_integral]
    have hh := tangent_east_green (z-(2*Real.cos φ:ℝ)) (by simpa using hz)
    have h := hh.1.trans hh.2
    convert h using 1
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [F]
    push_cast
    ring
  simp_rw [hinner]
  rw [angle_integral]

end HarperSquare.ProveSiteRes
