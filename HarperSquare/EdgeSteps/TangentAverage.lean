import HarperSquare.EdgeSteps.SignedAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

lemma quadratic_denominator_positive (A B ψ : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < A*Real.cos ψ^2+B*Real.sin ψ^2 := by
  by_cases hc : Real.cos ψ = 0
  · have hs : Real.sin ψ^2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ]
    simp [hc,hs,hB]
  · have hp := mul_pos hA (sq_pos_of_ne_zero hc)
    have hn := mul_nonneg hB.le (sq_nonneg (Real.sin ψ))
    linarith

/-- Proposition 9.4: tangent substitution for the second angle. The
arctangent primitive records the substitution, including its infinite
upper endpoint; it uses no Fourier or harmonic reconstruction. -/
lemma tangent_quarter_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ ψ in (0:ℝ)..Real.pi/2,
      (A*Real.cos ψ^2+B*Real.sin ψ^2)⁻¹) =
        (Real.pi/2)/(Real.sqrt A*Real.sqrt B) := by
  let a := Real.sqrt A
  let b := Real.sqrt B
  let k := b/a
  let H := fun ψ : ℝ => Real.arctan (k*Real.tan ψ)/(a*b)
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  have hb : 0 < b := Real.sqrt_pos.mpr hB
  have hk : 0 < k := div_pos hb ha
  have ha2 : a^2 = A := Real.sq_sqrt hA.le
  have hb2 : b^2 = B := Real.sq_sqrt hB.le
  have hd (ψ : ℝ) (hψ : ψ ∈ Ioo 0 (Real.pi/2)) :
      HasDerivAt H (A*Real.cos ψ^2+B*Real.sin ψ^2)⁻¹ ψ := by
    have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hψ.1,Real.pi_pos],hψ.2⟩
    have hh := ((Real.hasDerivAt_arctan (k*Real.tan ψ)).comp ψ
      ((Real.hasDerivAt_tan hc.ne').const_mul k)).div_const (a*b)
    convert hh using 1
    dsimp [k]
    rw [Real.tan_eq_sin_div_cos]
    have hden := quadratic_denominator_positive A B ψ hA hB
    rw [← ha2,← hb2]
    field_simp [ha.ne',hb.ne',hc.ne']
    <;> dsimp [k]
    <;> field_simp [ha.ne']
    <;> ring
  have hi : IntervalIntegrable (fun ψ : ℝ =>
      (A*Real.cos ψ^2+B*Real.sin ψ^2)⁻¹) volume 0 (Real.pi/2) :=
    (Continuous.inv₀ (by fun_prop)
      (fun ψ => (quadratic_denominator_positive A B ψ hA hB).ne')).intervalIntegrable _ _
  have h0 : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt H 0 := by
      dsimp [H]
      exact ((Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.mul (Real.hasDerivAt_tan (by norm_num : Real.cos (0:ℝ) ≠ 0)).continuousAt)).div_const _)
    simpa [H] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have htop : Tendsto H (𝓝[<] (Real.pi/2)) (𝓝 ((Real.pi/2)/(a*b))) := by
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_pi_div_two.const_mul_atTop hk)).div_const _
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    Real.pi_div_two_pos hd hi h0 htop

/-- The second-angle kernel average after fair-sign averaging. -/
lemma second_angle_average (lam1 x : ℝ) (hlam : |lam1| ≤ 1) (hx : |x| < 1) :
    (2/Real.pi)*(∫ ψ₂ in (0:ℝ)..Real.pi/2,
      (1-(twoAngleRadius lam1 ψ₂)^2*x^2)⁻¹) =
        ((Real.sqrt (1-lam1^2*x^2))*(Real.sqrt (1-x^2)))⁻¹ := by
  have hxp : 0 < 1-x^2 := by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr hx]
  have hl2 := (sq_le_one_iff_abs_le_one lam1).mpr hlam
  have hm := mul_le_mul_of_nonneg_right hl2 (sq_nonneg x)
  have hAp : 0 < 1-lam1^2*x^2 := by nlinarith
  simp_rw [two_angle_kernel_denominator]
  rw [tangent_quarter_integral _ _ hAp hxp]
  field_simp

/-- Proposition 9.4, first paragraph: fair sign, tangent substitution
in the second angle, then the defining elliptic integral in the first. -/
lemma two_angle_kernel_average (x : ℝ) (hx : |x| < 1) :
    (2/Real.pi)^2 * (∫ ψ₁ in (0:ℝ)..Real.pi/2, ∫ ψ₂ in (0:ℝ)..Real.pi/2,
      ((1-twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹+
        (1+twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹)/2) =
      M x/Real.sqrt (1-x^2) := by
  have hsign (ψ₁ ψ₂ : ℝ) :
      ((1-twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹+
        (1+twoAngleRadius (Real.sin ψ₁) ψ₂*x)⁻¹)/2 =
        (1-(twoAngleRadius (Real.sin ψ₁) ψ₂)^2*x^2)⁻¹ := by
    apply fair_sign_kernel _ x _ hx
    rw [abs_of_nonneg (twoAngleRadius_bounds _ _ (Real.abs_sin_le_one ψ₁)).1]
    exact (twoAngleRadius_bounds _ _ (Real.abs_sin_le_one ψ₁)).2
  simp_rw [hsign]
  calc
    _ = (2/Real.pi)*(∫ ψ₁ in (0:ℝ)..Real.pi/2,
        (2/Real.pi)*(∫ ψ₂ in (0:ℝ)..Real.pi/2,
          (1-(twoAngleRadius (Real.sin ψ₁) ψ₂)^2*x^2)⁻¹)) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = (2/Real.pi)*(∫ ψ₁ in (0:ℝ)..Real.pi/2,
        (Real.sqrt (1-(Real.sin ψ₁)^2*x^2)*Real.sqrt (1-x^2))⁻¹) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro ψ₁ _
      exact second_angle_average _ _ (Real.abs_sin_le_one ψ₁) hx
    _ = M x/Real.sqrt (1-x^2) := by
      have he (ψ : ℝ) :
          (Real.sqrt (1-(Real.sin ψ)^2*x^2)*Real.sqrt (1-x^2))⁻¹ =
            (Real.sqrt (1-x^2))⁻¹*(delta x ψ)⁻¹ := by
        rw [mul_inv_rev]
        congr 2
        unfold delta
        congr 1
        ring
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul]
      unfold M K
      ring

end HarperSquare.EdgeSteps
