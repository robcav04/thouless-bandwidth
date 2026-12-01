import HarperSquare.FoldProofs.ReferenceBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem logarithmic_tangent_integral :
    IntervalIntegrable (fun ψ : ℝ => Real.log (Real.tan (ψ/2))) volume 0 (Real.pi/2) ∧
    (∫ ψ in (0:ℝ)..Real.pi/2, Real.log (Real.tan (ψ/2))) = -2*catalan := by
  let f : ℝ → ℝ := fun t => 2*Real.arctan t
  let f' : ℝ → ℝ := fun t => 2/(1+t^2)
  let g : ℝ → ℝ := fun ψ => Real.log (Real.tan (ψ/2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    convert (Real.hasDerivAt_arctan t).const_mul 2 using 1 <;> dsimp [f, f']; ring
  have hp : ∀ t ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1), 0 ≤ f' t := by
    intro t _
    dsimp [f']
    positivity
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = Real.pi/2 := by simp [f, Real.arctan_one]; ring
  have he (t : ℝ) : (g ∘ f) t*f' t = -2*((-Real.log t)/(1+t^2)) := by
    dsimp [g, f, f']
    rw [show 2*Real.arctan t/2 = Real.arctan t by ring, Real.tan_arctan]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (g ∘ f) t*f' t) volume 0 1 := by
    have hh := (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 1)).mul_continuousOn
      (g := fun t : ℝ => 2/(1+t^2)) (by
        apply Continuous.continuousOn
        exact continuous_const.div (by fun_prop) (fun t => by positivity))
    convert hh using 1
    funext t
    dsimp [g, f, f']
    rw [show 2*Real.arctan t/2 = Real.arctan t by ring, Real.tan_arctan]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hf.continuousOn (fun t _ => hd t) hp
  have hig := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := g) hf.continuousOn (fun t _ => hd t) hp).mp hi
  rw [h0, h1] at hsub hig
  refine ⟨hig, ?_⟩
  rw [← hsub]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, catalan_log_integral]

theorem log_tangent_hasDerivAt (ψ : ℝ) (hψ : ψ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun u : ℝ => Real.log (Real.tan (u/2))) (1/Real.sin ψ) ψ := by
  have hc : 0 < Real.cos (ψ/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2]⟩
  have hs : 0 < Real.sin (ψ/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.1]) (by linarith [hψ.2, Real.pi_pos])
  have ht : Real.tan (ψ/2) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; positivity
  have htder : HasDerivAt (fun u : ℝ => Real.tan (u/2))
      ((1/Real.cos (ψ/2)^2)*(1/2)) ψ := by
    simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm] using
      ((Real.hasDerivAt_tan (x := ψ/2) hc.ne').scomp ψ ((hasDerivAt_id ψ).div_const 2))
  have hh := htder.log ht
  convert hh using 1
  rw [Real.tan_eq_sin_div_cos]
  have hdouble : Real.sin ψ = 2*Real.sin (ψ/2)*Real.cos (ψ/2) := by
    convert Real.sin_two_mul (ψ/2) using 1 <;> congr 1 <;> ring
  rw [hdouble]
  field_simp

theorem tangent_log_boundary :
    Tendsto (fun ψ : ℝ => ψ*Real.log (Real.tan (ψ/2))) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun ψ : ℝ => Real.tan (ψ/2)) (1/2) 0 := by
    have hh := (Real.hasDerivAt_tan (x := (0:ℝ)/2) (by norm_num)).scomp
      0 ((hasDerivAt_id (0:ℝ)).div_const 2)
    simpa only [Function.comp_def, id_eq, zero_div, Real.cos_zero, one_pow,
      div_one, smul_eq_mul, mul_one] using hh
  have hr : Tendsto (fun ψ : ℝ => Real.tan (ψ/2)/ψ) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hl := (Real.continuousAt_log (by norm_num : (1/2:ℝ) ≠ 0)).tendsto.comp hr
  have hid : Tendsto (fun ψ : ℝ => ψ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hprod := hid.mul hl
  have hbase : Tendsto (fun ψ : ℝ => ψ*Real.log ψ) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1 by norm_num)
  have he : (fun ψ : ℝ => ψ*Real.log (Real.tan (ψ/2))) =ᶠ[𝓝[>] 0]
      (fun ψ => ψ*Real.log ψ+ψ*Real.log (Real.tan (ψ/2)/ψ)) := by
    filter_upwards [hr.eventually_ne (by norm_num : (1/2:ℝ) ≠ 0)] with ψ hψ
    have hz : ψ ≠ 0 := by intro h; subst ψ; simp at hψ
    have ht : Real.tan (ψ/2) ≠ 0 := by intro h; rw [h, zero_div] at hψ; exact hψ rfl
    rw [Real.log_div ht hz]
    ring
  simpa only [zero_mul, add_zero] using (hbase.add hprod).congr' he.symm

theorem angle_integral_catalan :
    (∫ ψ in (0:ℝ)..Real.pi/2, ψ/Real.sin ψ) = 2*catalan := by
  have hd : ∀ ψ ∈ Ioo (0:ℝ) (Real.pi/2),
      HasDerivAt (fun u : ℝ => u*Real.log (Real.tan (u/2)))
        (Real.log (Real.tan (ψ/2))+ψ/Real.sin ψ) ψ := by
    intro ψ hψ
    convert (hasDerivAt_id ψ).mul (log_tangent_hasDerivAt ψ ⟨hψ.1, by linarith [hψ.2, Real.pi_pos]⟩) using 1
    · rfl
    · simp only [id_eq, one_mul]
      ring
  have hb : Tendsto (fun ψ : ℝ => ψ*Real.log (Real.tan (ψ/2)))
      (𝓝[<] (Real.pi/2)) (𝓝 0) := by
    have hc := continuousAt_id.mul (log_tangent_hasDerivAt (Real.pi/2)
      ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩).continuousAt
    have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi/2)))
    simpa [Pi.mul_def, id_eq, show Real.pi/2/2 = Real.pi/4 by ring, Real.tan_pi_div_four] using hh
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    Real.pi_div_two_pos hd (logarithmic_tangent_integral.1.add angle_ratio_integrable)
    tangent_log_boundary hb
  rw [intervalIntegral.integral_add logarithmic_tangent_integral.1 angle_ratio_integrable,
    logarithmic_tangent_integral.2] at hFTC
  linarith

theorem reference_band_integral : 4*(∫ x in (-1:ℝ)..1, M x) = target := by
  rw [reference_angle_integral, angle_integral_catalan, target]
  ring

end HarperSquare.FoldProofs
