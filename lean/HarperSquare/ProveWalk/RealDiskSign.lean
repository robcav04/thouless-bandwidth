import HarperSquare.ProveWalk.CircuitSigns
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Proposition 7.3 Step 3, final comparison: a real,
nonvanishing disk orbit has a constant strict sign. Its positive-time
readout 4r/(1-r^2) has exactly that sign. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma positive_disk_readout (r : ℝ → ℝ) (hc : Continuous r) (T : ℝ) (hT : 0 < T)
    (hd : ∀ v, |r v| < 1) (hp : ∀ v, 0 < r v) :
    0 < (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, 4*r v/(1-r v^2)) := by
  have hden (v : ℝ) : 0 < 1-r v^2 := by
    have h := abs_lt.mp (hd v)
    nlinarith [mul_pos (by linarith : 0 < 1-r v) (by linarith : 0 < 1+r v)]
  have hF : Continuous (fun v => 4*r v/(1-r v^2)) :=
    (continuous_const.mul hc).div (continuous_const.sub (hc.pow 2)) (fun v => (hden v).ne')
  have hpos (v : ℝ) : 0 < 4*r v/(1-r v^2) := div_pos (mul_pos (by norm_num) (hp v)) (hden v)
  have hI := intervalIntegral.integral_pos hT hF.continuousOn (fun v hv => (hpos v).le)
    ⟨0,⟨le_rfl,hT.le⟩,hpos 0⟩
  exact mul_pos (inv_pos.mpr (by positivity)) hI

lemma real_disk_readout_sign (r : ℝ → ℝ) (hc : Continuous r) (T : ℝ) (hT : 0 < T)
    (hd : ∀ v, |r v| < 1) (hne : ∀ v, r v ≠ 0) :
    ∀ v, realSign (r v) = realSign ((2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, 4*r v/(1-r v^2))) := by
  by_cases h0 : 0 < r 0
  · have hp := continuous_nonzero_positive r hc hne 0 h0
    have hI := positive_disk_readout r hc T hT hd hp
    intro v
    simp only [realSign,if_pos (hp v),if_pos hI]
  · have hneg0 : r 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0) (hne 0)
    have hposneg : ∀ v, 0 < -r v := continuous_nonzero_positive (fun v => -r v) hc.neg
      (fun v => neg_ne_zero.mpr (hne v)) 0 (neg_pos.mpr hneg0)
    have hI := positive_disk_readout (fun v => -r v) hc.neg T hT
      (fun v => by simpa only [abs_neg] using hd v) hposneg
    have he : (fun v => 4*(-r v)/(1-(-r v)^2)) = (fun v => -(4*r v/(1-r v^2))) := by
      funext v
      ring
    rw [he,intervalIntegral.integral_neg,mul_neg] at hI
    have hnegI : (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, 4*r v/(1-r v^2)) < 0 := neg_pos.mp hI
    intro v
    have hv : r v < 0 := neg_pos.mp (hposneg v)
    simp only [realSign,if_neg (not_lt_of_ge hv.le),if_pos hv,
      if_neg (not_lt_of_ge hnegI.le),if_pos hnegI]

end HarperSquare.ProveWalk
