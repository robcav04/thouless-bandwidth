import HarperSquare.FoldProofs.LogBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem reference_weighted_endpoint (e : ℝ) (he : |e| = 1) :
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[band] e) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := logarithmic_bound
  have ha₀ : Tendsto (fun x : ℝ => 1-|x|) (𝓝[band] e) (𝓝 0) := by
    simpa only [he, sub_self] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (continuous_abs.tendsto e)).mono_left
        (nhdsWithin_le_nhds (s := band))
  have ha : Tendsto (fun x : ℝ => 1-|x|) (𝓝[band] e) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ha₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (abs_lt.mpr hx)
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (1-|x|)) (𝓝[band] e) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ha₀
  have hl : Tendsto (fun t : ℝ => Real.sqrt t*|Real.log t|) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2)).abs
    simp only [abs_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht (1/2:ℝ)), Real.sqrt_eq_rpow]
    ring
  have ht : Tendsto (fun x : ℝ => C*Real.sqrt 2*
      (Real.sqrt (1-|x|)+Real.sqrt (1-|x|)*|Real.log (1-|x|)|)) (𝓝[band] e) (𝓝 0) := by
    simpa only [add_zero, mul_zero, Function.comp_def] using tendsto_const_nhds.mul (hsqrt.add (hl.comp ha))
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : |x| < 1 := abs_lt.mpr hx
  have hs : Real.sqrt (1-x^2) ≤ Real.sqrt 2*Real.sqrt (1-|x|) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x|-1)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (1-x^2)*(C*(1+|Real.log (1-|x|)|)) :=
      mul_le_mul_of_nonneg_left (hbound x hx) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt 2*Real.sqrt (1-|x|))*(C*(1+|Real.log (1-|x|)|)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem reference_endpoint_heights :
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[>] (-1:ℝ)) (𝓝 0) := by
  constructor
  · simpa only [band, nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ)<1)] using
      reference_weighted_endpoint 1 (by norm_num)
  · simpa only [band, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ)<1)] using
      reference_weighted_endpoint (-1) (by norm_num)

end HarperSquare.FoldProofs
