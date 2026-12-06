import HarperSquare.EdgeSteps.TangentAverage
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

/-- Proposition 9.4: λ₁=sin ψ₁, including its quarter-angle density. -/
lemma quarter_sine_substitution (Φ : ℝ → ℝ) :
    (∫ ψ in (0:ℝ)..Real.pi/2, Φ (Real.sin ψ)) =
      ∫ l in (0:ℝ)..1, Φ l*(Real.sqrt (1-l^2))⁻¹ := by
  have hd (l : ℝ) (hl : l ∈ Ioo (0:ℝ) 1) :
      HasDerivAt Real.arcsin ((Real.sqrt (1-l^2))⁻¹) l := by
    simpa only [one_div] using Real.hasDerivAt_arcsin (by linarith [hl.1] : l ≠ -1) hl.2.ne
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1)
    (f := Real.arcsin) (f' := fun l => (Real.sqrt (1-l^2))⁻¹)
    (g := fun ψ => Φ (Real.sin ψ)) Real.continuous_arcsin.continuousOn
    (fun l hl => hd l (by simpa using hl))
    (fun l hl => inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Real.arcsin_zero,Real.arcsin_one] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro l hl
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hl
  dsimp only [Function.comp_apply]
  rw [Real.sin_arcsin (by linarith [hl.1]) hl.2]

lemma radius_hasDerivAt (l ψ : ℝ) (hl : 0 < l) :
    HasDerivAt (twoAngleRadius l)
      ((1-l^2)*Real.sin ψ*Real.cos ψ/twoAngleRadius l ψ) ψ := by
  have hpos : 0 < l^2*Real.cos ψ^2+Real.sin ψ^2 := by
    by_cases hc : Real.cos ψ = 0
    · have hs : Real.sin ψ^2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ]
      simp [hc,hs]
    · have hp := mul_pos (sq_pos_of_pos hl) (sq_pos_of_ne_zero hc)
      nlinarith [sq_nonneg (Real.sin ψ)]
  have hd := ((((Real.hasDerivAt_cos ψ).pow 2).const_mul (l^2)).add
    ((Real.hasDerivAt_sin ψ).pow 2)).sqrt hpos.ne'
  simp only [Pi.add_apply,Pi.pow_apply] at hd
  convert hd using 1
  · rfl
  · unfold twoAngleRadius
    field_simp
    <;> ring

/-- Proposition 9.4: the positive-radius part of the conditional
Jacobian. The independent sign contributes the additional factor 1/2. -/
lemma conditional_radius_substitution (l : ℝ) (hl : 0 < l) (hl1 : l < 1)
    (Φ : ℝ → ℝ) :
    (∫ ψ in (0:ℝ)..Real.pi/2, Φ (twoAngleRadius l ψ)) =
      ∫ r in l..1, Φ r*r/
        (Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2)) := by
  let D := fun ψ => (1-l^2)*Real.sin ψ*Real.cos ψ/twoAngleRadius l ψ
  have hc : Continuous (twoAngleRadius l) := by unfold twoAngleRadius; fun_prop
  have hd (ψ : ℝ) : HasDerivAt (twoAngleRadius l) (D ψ) ψ := radius_hasDerivAt l ψ hl
  have hD (ψ : ℝ) (hψ : ψ ∈ Ioo 0 (Real.pi/2)) : 0 ≤ D ψ := by
    have hs : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc
      ⟨hψ.1.le,by linarith [hψ.2,Real.pi_pos]⟩
    have hcos : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hψ.1,Real.pi_pos],hψ.2.le⟩
    dsimp [D]
    exact div_nonneg (mul_nonneg (mul_nonneg (by nlinarith) hs) hcos) (Real.sqrt_nonneg _)
  let G := fun r : ℝ => Φ r*r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := Real.pi/2) (f := twoAngleRadius l) (f' := D)
    (g := G) hc.continuousOn (fun ψ _ => hd ψ)
    (fun ψ hψ => hD ψ (by simpa only [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] using hψ))
  have h0 : twoAngleRadius l 0 = l := by simp [twoAngleRadius,Real.sqrt_sq hl.le]
  have h1 : twoAngleRadius l (Real.pi/2) = 1 := by simp [twoAngleRadius]
  rw [h0,h1] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ ψ : ℝ ∂volume, ψ ≠ Real.pi/2 := by apply ae_iff.mpr; simp
  filter_upwards [hne] with ψ hψne hψ
  rw [uIoc_of_le Real.pi_div_two_pos.le] at hψ
  have hψ' : ψ ∈ Ioo 0 (Real.pi/2) := ⟨hψ.1,lt_of_le_of_ne hψ.2 hψne⟩
  have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ'.1
    (by linarith [hψ'.2,Real.pi_pos])
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hψ'.1,Real.pi_pos],hψ'.2⟩
  have hj := conditional_angle_jacobian l ψ hl.le hl1.le ⟨hψ'.1.le,hψ'.2.le⟩
  have hnum : 0 < (1-l^2)*Real.sin ψ*Real.cos ψ := by
    apply mul_pos (mul_pos (by nlinarith) hs) hcos
  have hr : 0 < twoAngleRadius l ψ := by
    unfold twoAngleRadius
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos hcos),sq_nonneg (Real.sin ψ)]
  dsimp [G,D,Function.comp_apply]
  rw [hj]
  have hbase : 1-l^2 ≠ 0 := by nlinarith
  field_simp [hbase]

/-- Proposition 9.4, second paragraph: the marginal substitution
λ₁=|λ| sin ψ_ref leaves exactly the elliptic integrand. -/
lemma marginal_sine_substitution (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∫ l in (0:ℝ)..r,
      (Real.sqrt (1-l^2)*Real.sqrt (r^2-l^2))⁻¹) = K r := by
  let f := fun ψ : ℝ => r*Real.sin ψ
  let G := fun l : ℝ => (Real.sqrt (1-l^2)*Real.sqrt (r^2-l^2))⁻¹
  have hd (ψ : ℝ) : HasDerivAt f (r*Real.cos ψ) ψ := (Real.hasDerivAt_sin ψ).const_mul r
  have hp (ψ : ℝ) (hψ : ψ ∈ Ioo 0 (Real.pi/2)) : 0 ≤ r*Real.cos ψ := by
    exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hψ.1,Real.pi_pos],hψ.2.le⟩)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := Real.pi/2) (f := f) (f' := fun ψ => r*Real.cos ψ)
    (g := G) (by dsimp [f]; fun_prop) (fun ψ _ => hd ψ)
    (fun ψ hψ => hp ψ (by simpa only [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] using hψ))
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f (Real.pi/2) = r := by simp [f]
  rw [h0,h1] at hsub
  rw [← hsub]
  unfold K
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ ψ : ℝ ∂volume, ψ ≠ Real.pi/2 := by apply ae_iff.mpr; simp
  filter_upwards [hne] with ψ hψne hψ
  rw [uIoc_of_le Real.pi_div_two_pos.le] at hψ
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hψ.1,Real.pi_pos],lt_of_le_of_ne hψ.2 hψne⟩
  have he : r^2-(r*Real.sin ψ)^2 = (r*Real.cos ψ)^2 := by
    nlinarith [congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq ψ)]
  dsimp [G,f,Function.comp_apply]
  rw [he,Real.sqrt_sq (mul_pos hr hc).le]
  unfold delta
  rw [show (r*Real.sin ψ)^2 = r^2*Real.sin ψ^2 by ring]
  field_simp

end HarperSquare.EdgeSteps
