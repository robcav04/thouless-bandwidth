import HarperSquare.MeasureTools
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Proposition 4.2: tangent half-angle integration. On the first
half-turn put v = tan(t/2); the rational differential is
2 dv / ((a+b)+(a-b)v²). Its arctangent primitive has endpoint limits
0 and π/sqrt(a²-b²). Reflect the second half-turn at the tangent pole.
No arccosine primitive or general scan-mean theorem is used. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.TransferSteps

theorem half_angle_integral (a b : ℝ) (hab : |b| < a) :
    (∫ t in (0:ℝ)..2*Real.pi, (a+b*Real.cos t)⁻¹) =
      2*Real.pi/Real.sqrt (a^2-b^2) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hp : 0 < a+b := by linarith [neg_abs_le b]
  have hm : 0 < a-b := by linarith [le_abs_self b]
  let c := Real.sqrt ((a-b)/(a+b))
  let s := Real.sqrt (a^2-b^2)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hm hp)
  have hrad : 0 < a^2-b^2 := by nlinarith [mul_pos hp hm]
  have hs : 0 < s := Real.sqrt_pos.mpr hrad
  have hc2 : c^2 = (a-b)/(a+b) := Real.sq_sqrt (div_pos hm hp).le
  have hsc : s*c = a-b := by
    apply (sq_eq_sq₀ (by positivity) hm.le).mp
    rw [mul_pow, show s^2=a^2-b^2 from Real.sq_sqrt hrad.le, hc2]
    field_simp
    <;> ring
  have hspc : s=(a+b)*c := by
    apply (sq_eq_sq₀ hs.le (mul_pos hp hc).le).mp
    rw [mul_pow,hc2,show s^2=a^2-b^2 from Real.sq_sqrt hrad.le]
    field_simp
    <;> ring
  let F : ℝ → ℝ := fun t => 2/s*Real.arctan (c*Real.tan (t/2))
  have hden (t : ℝ) : 0 < a+b*Real.cos t := by
    have hh : |b*Real.cos t| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one t)
    linarith [(abs_le.mp hh).1]
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
      HasDerivAt F ((a+b*Real.cos t)⁻¹) t := by
    have hcos : Real.cos (t/2) ≠ 0 := ne_of_gt
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,ht.1], by linarith [ht.2]⟩)
    have ht' := (Real.hasDerivAt_tan hcos).comp t ((hasDerivAt_id t).div_const 2)
    have hh := ((Real.hasDerivAt_arctan (c*Real.tan (t/2))).comp t
      (ht'.const_mul c)).const_mul (2/s)
    convert hh using 1
    dsimp [F]
    rw [Real.tan_eq_sin_div_cos]
    have hdouble : Real.cos t=2*Real.cos (t/2)^2-1 := by
      simpa only [show 2*(t/2)=t by ring] using Real.cos_two_mul (t/2)
    have hcs := Real.sin_sq_add_cos_sq (t/2)
    have hd : 1+(c*(Real.sin (t/2)/Real.cos (t/2)))^2 ≠ 0 := by positivity
    field_simp [hs.ne',hcos,hd,(hden t).ne']
    rw [hdouble]
    have hc2' : c^2*(a+b)=a-b := (eq_div_iff hp.ne').mp hc2
    rw [hspc]
    linear_combination c*(a-b)*hcs+c*Real.sin (t/2)^2*hc2'
  have hzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.hasDerivAt_tan (by norm_num : Real.cos ((0:ℝ)/2) ≠ 0)).comp
      (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)
    have hh : ContinuousAt F 0 := (((Real.hasDerivAt_arctan
      (c*Real.tan ((0:ℝ)/2))).comp 0 (ht.const_mul c)).const_mul (2/s)).continuousAt
    simpa [F] using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun t : ℝ => t/2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi/2)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < Real.pi at ht
    change t/2 < Real.pi/2
    linarith
  have hpole : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi/s)) := by
    have hv := Real.tendsto_tan_pi_div_two.comp hhalf
    have hv' := hv.const_mul_atTop hc
    have hh := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hv'
    convert hh.const_mul (2/s) using 1 <;> (try rfl) <;> ring
  have hcont : Continuous (fun t => (a+b*Real.cos t)⁻¹) :=
    (by fun_prop : Continuous (fun t => a+b*Real.cos t)).inv₀ (fun t => (hden t).ne')
  have hfirst := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    Real.pi_pos hderiv (hcont.intervalIntegrable 0 Real.pi) hzero hpole
  simp only [sub_zero] at hfirst
  have hreflect (t : ℝ) : (a+b*Real.cos (2*Real.pi-t))⁻¹ =
      (a+b*Real.cos t)⁻¹ := by rw [Real.cos_two_pi_sub]
  have hsecond := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := Real.pi)
    (fun t => (a+b*Real.cos t)⁻¹) (2*Real.pi)
  simp only [hreflect,sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring] at hsecond
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2*Real.pi)),
    ← hsecond,hfirst]
  dsimp [s]
  ring

/-- Proposition 4.3's doubled auxiliary circle; it covers the ordinary
angle twice, with the same normalized mean. -/
theorem half_angle_double (a b : ℝ) (hab : |b| < a) :
    (∫ t in (0:ℝ)..2*Real.pi, (a+b*Real.cos (2*t))⁻¹) =
      2*Real.pi/Real.sqrt (a^2-b^2) := by
  let h : ℝ → ℝ := fun t => (a+b*Real.cos t)⁻¹
  have hd (t : ℝ) : 0 < a+b*Real.cos t := by
    have hh : |b*Real.cos t| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one t)
    linarith [(abs_le.mp hh).1]
  have hc : Continuous h := (by fun_prop : Continuous
    (fun t => a+b*Real.cos t)).inv₀ (fun t => (hd t).ne')
  have hp : Function.Periodic h (2*Real.pi) := by intro t; simp [h,Real.cos_add_two_pi]
  have hz := hp.intervalIntegral_add_zsmul_eq 2 0 (fun a b => hc.intervalIntegrable a b)
  norm_num at hz
  rw [show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring] at hz
  have hs := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 2*Real.pi)
    h (by norm_num : (2:ℝ) ≠ 0)
  norm_num only [mul_zero,smul_eq_mul] at hs
  rw [show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring,hz] at hs
  change (∫ t in (0:ℝ)..2*Real.pi, h (2*t)) = _
  rw [hs]
  change (1/2:ℝ)*(2*(∫ t in (0:ℝ)..2*Real.pi, (a+b*Real.cos t)⁻¹)) = _
  rw [half_angle_integral a b hab]
  ring

/-- Proposition 4.3's opening constant-term integral, reduced to the
same tangent substitution as Proposition 4.2. -/
theorem reciprocal_quadratic_full (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (∫ t in (0:ℝ)..2*Real.pi, (c*Real.cos t^2+d*Real.sin t^2)⁻¹) =
      2*Real.pi/Real.sqrt (c*d) := by
  have hab : |(c-d)/2| < (c+d)/2 := by rw [abs_lt]; constructor <;> linarith
  have he (t : ℝ) : c*Real.cos t^2+d*Real.sin t^2 =
      (c+d)/2+(c-d)/2*Real.cos (2*t) := by
    rw [Real.cos_two_mul]
    linear_combination d*(Real.sin_sq_add_cos_sq t)
  simp_rw [he]
  rw [half_angle_double _ _ hab,show ((c+d)/2)^2-((c-d)/2)^2=c*d by ring]

end HarperSquare.TransferSteps
