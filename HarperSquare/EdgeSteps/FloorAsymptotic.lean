import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Tactic

noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.EdgeSteps

def logarithmicDenominator (L : ℝ) : ℝ := Real.log (160*(1+L))

/-- The elementary logarithmic comparison in the last paragraph of
Proposition 9.1: log(160(1+L))~log L. -/
lemma logarithmicDenominator_ratio :
    Tendsto (fun L : ℝ => logarithmicDenominator L/Real.log L) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun L : ℝ => logarithmicDenominator L-Real.log L)
      atTop (𝓝 (Real.log 160)) := by
    have ht := (Real.tendsto_log_comp_add_sub_log (1:ℝ)).const_add (Real.log 160)
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    unfold logarithmicDenominator
    rw [Real.log_mul (by norm_num : (160:ℝ) ≠ 0) (by linarith : 1+L ≠ 0)]
    simp only [add_comm L 1]
    ring
  have hzero := hdiff.div_atTop Real.tendsto_log_atTop
  have ht := hzero.const_add 1
  apply (show Tendsto (fun L : ℝ => 1+(logarithmicDenominator L-Real.log L)/Real.log L)
    atTop (𝓝 1) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  have hn := (Real.log_pos hL).ne'
  field_simp
  <;> ring

lemma logarithmic_cutoff_tendsto :
    Tendsto (fun L : ℝ => L/(2*logarithmicDenominator L)) atTop atTop := by
  have hz := logarithmicDenominator_ratio.mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hzero : Tendsto (fun L : ℝ => 2*logarithmicDenominator L/L) atTop (𝓝 0) := by
    have hh := hz.const_mul 2
    apply (show Tendsto (fun L : ℝ => 2*((logarithmicDenominator L/Real.log L)*(Real.log L/L)))
      atTop (𝓝 0) by simpa using hh).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    have hn := (Real.log_pos hL).ne'
    have hLn : L ≠ 0 := by linarith
    field_simp
  have hpos : Tendsto (fun L : ℝ => 2*logarithmicDenominator L/L) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hzero,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
    have hA : 0 < logarithmicDenominator L := Real.log_pos (by nlinarith)
    exact div_pos (mul_pos (by norm_num) hA) (by linarith)
  simpa only [Function.comp_def,inv_div,inv_mul_eq_div,one_div,inv_inv] using
    tendsto_inv_nhdsGT_zero.comp hpos

/-- Proposition 9.1, end of Step 5: retain the exact floor asymptotic,
not only the sufficient upper estimate for the final big-O rate. -/
lemma real_rate_floor_asymptotic :
    Tendsto (fun L : ℝ =>
      (⌊L/(2*logarithmicDenominator L)⌋₊:ℝ)/(L/(2*Real.log L))) atTop (𝓝 1) := by
  have hf := (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)/x) atTop (𝓝 1)).comp
    logarithmic_cutoff_tendsto
  have hi := logarithmicDenominator_ratio.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hh := hf.mul hi
  apply (show Tendsto (fun L : ℝ =>
      ((⌊L/(2*logarithmicDenominator L)⌋₊:ℝ)/(L/(2*logarithmicDenominator L)))*
        (logarithmicDenominator L/Real.log L)⁻¹) atTop (𝓝 1) by simpa using hh).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  have hLp : 0 < L := by linarith
  have hlp : 0 < Real.log L := Real.log_pos hL
  have hA : 0 < logarithmicDenominator L := Real.log_pos (by nlinarith)
  field_simp
  <;> ring

theorem rate_floor_asymptotic :
    Tendsto (fun q : ℕ =>
      (⌊Real.log q/(2*Real.log (160*(1+Real.log q)))⌋₊:ℝ)/
        (Real.log q/(2*Real.log (Real.log q)))) atTop (𝓝 1) := by
  exact real_rate_floor_asymptotic.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop))

end HarperSquare.EdgeSteps

