import HarperSquare.ExampleProofs.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Example 3.3: the tangent half-angle change of variables.
Reflection reduces the turn to two quarter-periods, so the substitution
has endpoints 0 and 1 and never crosses a pole of tan. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set
namespace HarperSquare.WalkSteps

lemma half_cos_ne_zero (t : ℝ) (ht : t∈Set.Icc 0 (Real.pi/2)) :
    Real.cos (t/2)≠0 := by
  apply (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩).ne'
  · linarith [Real.pi_pos,ht.1,ht.2]
  · linarith [Real.pi_pos,ht.1,ht.2]

lemma tangent_quarter_substitution (lam : ℝ) (hl : |lam|<1) :
    (∫ t in (0:ℝ)..Real.pi/2, (1-lam*Real.cos t)⁻¹) =
      ∫ y in (0:ℝ)..1, 2/((1-lam)+(1+lam)*y^2) := by
  let g : ℝ → ℝ := fun y => 2/((1-lam)+(1+lam)*y^2)
  have hden (y : ℝ) : 0 < (1-lam)+(1+lam)*y^2 :=
    add_pos_of_pos_of_nonneg (by linarith [(abs_lt.mp hl).2])
      (mul_nonneg (by linarith [(abs_lt.mp hl).1]) (sq_nonneg y))
  have hg : Continuous g := continuous_const.div (by fun_prop) (fun y => (hden y).ne')
  have hder (t : ℝ) (ht : t∈Set.uIcc 0 (Real.pi/2)) :
      HasDerivAt (fun t : ℝ => Real.tan (t/2))
        ((Real.cos (t/2)^2)⁻¹/2) t := by
    have ht' : t∈Set.Icc 0 (Real.pi/2) := by
      simpa only [Set.uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] using ht
    convert (Real.hasDerivAt_tan (half_cos_ne_zero t ht')).comp t
      ((hasDerivAt_id t).div_const 2) using 1
    · rfl
    · simp only [one_div]
      ring
  have hcont : ContinuousOn (fun t : ℝ => (Real.cos (t/2)^2)⁻¹/2)
      (Set.uIcc 0 (Real.pi/2)) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    apply pow_ne_zero 2
    apply half_cos_ne_zero
    simpa only [Set.uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] using ht
  have hsub := intervalIntegral.integral_comp_mul_deriv hder hcont hg
  have hp (t : ℝ) (ht : t∈Set.uIcc 0 (Real.pi/2)) :
      g (Real.tan (t/2))*((Real.cos (t/2)^2)⁻¹/2) = (1-lam*Real.cos t)⁻¹ := by
    have ht' : t∈Set.Icc 0 (Real.pi/2) := by
      simpa only [Set.uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] using ht
    have hc := half_cos_ne_zero t ht'
    have hk := (kernel_denominator_pos lam (Real.cos t) hl (Real.abs_cos_le_one t)).ne'
    dsimp [g]
    rw [Real.tan_eq_sin_div_cos]
    have hdouble : Real.cos t=Real.cos (t/2)^2-Real.sin (t/2)^2 := by
      simpa only [show 2*(t/2)=t by ring] using Real.cos_two_mul' (t/2)
    have he : (1-lam)+(1+lam)*(Real.sin (t/2)/Real.cos (t/2))^2 =
        (1-lam*Real.cos t)/Real.cos (t/2)^2 := by
      rw [hdouble]
      field_simp [hc]
      nlinarith [Real.sin_sq_add_cos_sq (t/2)]
    rw [he]
    field_simp [hc,hk]
  calc
    _ = ∫ t in (0:ℝ)..Real.pi/2, g (Real.tan (t/2))*((Real.cos (t/2)^2)⁻¹/2) :=
      intervalIntegral.integral_congr (fun t ht => (hp t ht).symm)
    _ = _ := by
      simpa only [Function.comp_apply, Real.tan_zero, zero_div, show Real.pi/2/2=Real.pi/4 by ring,
        Real.tan_pi_div_four, g] using hsub

lemma rational_quarter_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ y in (0:ℝ)..1, 2/(a^2+b^2*y^2)) =
      2/(a*b)*Real.arctan (b/a) := by
  let F : ℝ → ℝ := fun y => 2/(a*b)*Real.arctan (b/a*y)
  have hd (y : ℝ) : HasDerivAt F (2/(a^2+b^2*y^2)) y := by
    have h := ((Real.hasDerivAt_arctan (b/a*y)).comp y
      ((hasDerivAt_id y).const_mul (b/a))).const_mul (2/(a*b))
    convert h using 1
    dsimp [F]
    have hden : a^2+b^2*y^2≠0 := by positivity
    have hden' : 1+(b/a*y)^2≠0 := by positivity
    field_simp [ha.ne', hb.ne', hden, hden']
    <;> ring
  have hc : Continuous (fun y : ℝ => 2/(a^2+b^2*y^2)) :=
    continuous_const.div (by fun_prop) (fun y => by positivity)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (hc.intervalIntegrable 0 1)
  simpa [F] using hi

lemma cosine_kernel_half_angle (lam : ℝ) (hl : |lam|<1) :
    (∫ t in (0:ℝ)..2*Real.pi, (1-lam*Real.cos t)⁻¹) =
      2*Real.pi/Real.sqrt (1-lam^2) := by
  let a := Real.sqrt (1-lam)
  let b := Real.sqrt (1+lam)
  have ha : 0<a := Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hl).2])
  have hb : 0<b := Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hl).1])
  have ha2 : a^2=1-lam := Real.sq_sqrt (by linarith [(abs_lt.mp hl).2])
  have hb2 : b^2=1+lam := Real.sq_sqrt (by linarith [(abs_lt.mp hl).1])
  have hq := tangent_quarter_substitution lam hl
  have hqm := tangent_quarter_substitution (-lam) (by simpa using hl)
  rw [← ha2, ← hb2, rational_quarter_integral a b ha hb] at hq
  simp only [sub_neg_eq_add, show (1:ℝ)+ -lam=1-lam by ring] at hqm
  rw [← hb2, ← ha2, rational_quarter_integral b a hb ha] at hqm
  let h : ℝ → ℝ := fun t => (1-lam*Real.cos t)⁻¹
  have hc : Continuous h := (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀
    (fun t => (kernel_denominator_pos lam (Real.cos t) hl (Real.abs_cos_le_one t)).ne')
  have href := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := Real.pi/2) h Real.pi
  simp only [sub_zero, show Real.pi-Real.pi/2=Real.pi/2 by ring] at href
  have href' : (∫ t in Real.pi/2..Real.pi, h t)=
      ∫ t in (0:ℝ)..Real.pi/2, (1-(-lam)*Real.cos t)⁻¹ := by
    rw [← href]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [h, Real.cos_pi_sub]
  have hhalf : (∫ t in (0:ℝ)..Real.pi, h t)=Real.pi/(a*b) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi/2)) (hc.intervalIntegrable (Real.pi/2) Real.pi), href']
    change (∫ t in (0:ℝ)..Real.pi/2, (1-lam*Real.cos t)⁻¹)+_=_
    rw [hq,hqm,mul_comm b a, show a/b=(b/a)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hb ha)]
    ring
  have href2 := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := Real.pi) h (2*Real.pi)
  simp only [sub_zero, show 2*Real.pi-Real.pi=Real.pi by ring] at href2
  have hperiod : (∫ t in Real.pi..2*Real.pi, h t)=(∫ t in (0:ℝ)..Real.pi, h t) := by
    rw [← href2]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [h,Real.cos_two_pi_sub]
  have hab : a*b=Real.sqrt (1-lam^2) := by
    dsimp only [a,b]
    rw [← Real.sqrt_mul (by linarith [(abs_lt.mp hl).2]),
      show (1-lam)*(1+lam)=1-lam^2 by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2*Real.pi)),
    hperiod,hhalf,hab]
  ring

end HarperSquare.WalkSteps
