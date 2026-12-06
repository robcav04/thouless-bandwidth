import HarperSquare.ProveSiteRes.TorusCover
import Mathlib.Analysis.Complex.SqrtDeriv

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def quarterKernel (z : ℂ) (φ : ℝ) : ℂ :=
  (Complex.sqrt (z-(4*Real.cos φ:ℝ))*Complex.sqrt (z+(4*Real.cos φ:ℝ)))⁻¹

theorem complex_sqrt_ne_zero (z : ℂ) (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  have he := complex_sqrt_square z
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact hz he.symm

theorem upper_shift_sqrt_continuous (z : ℂ) (hz : 0 < z.im) (b : ℝ → ℝ)
    (hb : Continuous b) : Continuous (fun φ : ℝ => Complex.sqrt (z+(b φ:ℂ))) := by
  have he : (fun φ : ℝ => Complex.sqrt (z+(b φ:ℂ))) = fun φ : ℝ =>
      (Real.sqrt ((‖z+(b φ:ℂ)‖+(z+(b φ:ℂ)).re)/2):ℂ)+
        (Real.sqrt ((‖z+(b φ:ℂ)‖-(z+(b φ:ℂ)).re)/2):ℂ)*Complex.I := by
    funext φ
    rw [Complex.sqrt_eq_real_add_ite]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero,ite_eq_left hz.le,one_mul]
  rw [he]
  fun_prop

theorem quarterKernel_continuous (z : ℂ) (hz : 0 < z.im) : Continuous (quarterKernel z) := by
  have ha := upper_shift_sqrt_continuous z hz (fun φ => -(4*Real.cos φ)) (by fun_prop)
  have hb := upper_shift_sqrt_continuous z hz (fun φ => 4*Real.cos φ) (by fun_prop)
  simp only [Complex.ofReal_neg,← sub_eq_add_neg] at ha
  apply (ha.mul hb).inv₀
  intro φ
  apply mul_ne_zero <;> apply complex_sqrt_ne_zero
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    exact hz.ne' hi
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.zero_im] at hi
    exact hz.ne' hi

theorem quadrant_average (F : ℝ → ℂ) (hF : Continuous F)
    (hper : Function.Periodic F Real.pi) (hsym : ∀ φ : ℝ, F (Real.pi-φ) = F φ) :
    (2*Real.pi:ℂ)⁻¹*(∫ φ in (0:ℝ)..2*Real.pi, F φ) =
      (2/Real.pi:ℂ)*(∫ φ in (0:ℝ)..Real.pi/2, F φ) := by
  have hhalf : (∫ φ in Real.pi/2..Real.pi, F φ) = ∫ φ in (0:ℝ)..Real.pi/2, F φ := by
    calc
      _ = ∫ φ in Real.pi/2..Real.pi, F (Real.pi-φ) :=
        intervalIntegral.integral_congr (fun φ _ => (hsym φ).symm)
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left F Real.pi,sub_self]
        congr 1
        ring
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 (Real.pi/2))
    (hF.intervalIntegrable (μ := volume) (Real.pi/2) Real.pi)
  have htwo := hper.intervalIntegral_add_zsmul_eq (2:ℤ) 0
    (fun a b => hF.intervalIntegrable (μ := volume) a b)
  simp only [zero_add,zsmul_eq_mul,Int.cast_ofNat] at htwo
  rw [htwo,← hsum,hhalf]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  <;> ring

/-- A.1 Step 2: after the measure-preserving two-angle covering, integrate
the second angle and reduce the remaining symmetric angle to one quadrant. -/
theorem free_green_quadrant (z : ℂ) (hz : 0 < z.im) : freeGreen z =
    (2/Real.pi:ℂ)*(∫ φ in (0:ℝ)..Real.pi/2, quarterKernel z φ) := by
  let F : ℝ × ℝ → ℂ := fun p => (z-(4*Real.cos p.1*Real.cos p.2:ℝ))⁻¹
  have hi : Integrable F angleTorus := by
    refine (integrable_const z.im⁻¹).mono' (by dsimp [F]; fun_prop) ?_
    exact Eventually.of_forall (fun p => inverse_real_norm_bound z hz _)
  have hmap : freeGreen z = ∫ p : ℝ × ℝ, F p ∂angleTorus := by
    rw [freeGreen,free_law_rotated,integral_map (by fun_prop) (by fun_prop)]
  rw [hmap]
  change (∫ p : ℝ × ℝ, F p ∂angleLaw.prod angleLaw) = _
  rw [integral_prod F hi]
  have hinner (φ : ℝ) : (∫ θ : ℝ, F (φ,θ) ∂angleLaw) = quarterKernel z φ := by
    rw [angle_integral]
    have h := one_angle_green z hz (2*Real.cos φ)
    have he : (2*(2*Real.cos φ):ℝ) = 4*Real.cos φ := by ring
    rw [he] at h
    exact h
  simp_rw [hinner]
  rw [angle_integral]
  apply quadrant_average _ (quarterKernel_continuous z hz)
  · intro φ
    simp only [quarterKernel,Real.cos_add_pi,mul_neg,Complex.ofReal_neg,sub_neg_eq_add]
    rw [← sub_eq_add_neg,mul_comm]
  · intro φ
    simp only [quarterKernel,Real.cos_pi_sub,mul_neg,Complex.ofReal_neg,sub_neg_eq_add]
    rw [← sub_eq_add_neg,mul_comm]

end HarperSquare.ProveSiteRes
