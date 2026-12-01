import HarperSquare.ProveResults.RateGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

noncomputable section
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def boundaryLog (s : ℝ) : ℝ := s*(1-Real.log s)

lemma boundaryLog_monotone : MonotoneOn boundaryLog (Ioc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc (0:ℝ) 1)
  · intro s hs
    exact (continuousAt_id.mul
      (continuousAt_const.sub (Real.continuousAt_log hs.1.ne'))).continuousWithinAt
  · intro s hs
    rw [interior_Ioc] at hs
    exact ((differentiableAt_id.mul
      ((hasDerivAt_const s (1:ℝ)).differentiableAt.sub (Real.differentiableAt_log hs.1.ne')))).differentiableWithinAt
  · intro s hs
    rw [interior_Ioc] at hs
    have hh := (hasDerivAt_id s).mul
      ((hasDerivAt_const s (1:ℝ)).sub (Real.hasDerivAt_log hs.1.ne'))
    have he : 1*(1-Real.log s)+s*(0-s⁻¹) = -Real.log s := by field_simp [hs.1.ne'] <;> ring
    have hderiv : deriv boundaryLog s = 1*(1-Real.log s)+s*(0-s⁻¹) := hh.deriv
    rw [hderiv, he]
    exact neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2.le)

lemma log_e_div (s : ℝ) (hs : 0 < s) :
    Real.log (Real.exp 1/s) = 1-Real.log s := by
  rw [Real.log_div (Real.exp_pos 1).ne' hs.ne', Real.log_exp]

/-- Step 4: the logarithmic elliptic bound in disk distance. -/
lemma disk_reference_log : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, |d| < 1 →
    M (diskLevel d) ≤ C*(1-Real.log (1-|d|)) := by
  obtain ⟨C,hC,hbound⟩ := reference_log_bound
  refine ⟨2*C,by positivity,?_⟩
  intro d hd
  have hx := diskLevel_mem d hd
  have hs : 0 < 1-|d| := by linarith
  have hxpos : 0 < 1-|diskLevel d| := by linarith [abs_lt.mpr hx]
  have hxle : 1-|diskLevel d| ≤ 1 := by linarith [abs_nonneg (diskLevel d)]
  have htip : (1-|d|)^2/2 ≤ 1-|diskLevel d| := by
    rw [(diskLevel_scales d hd).1]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith [(sq_lt_one_iff_abs_lt_one d).mpr hd]
  have hlog := Real.log_le_log (show 0 < (1-|d|)^2/2 by positivity) htip
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
  norm_num at hlog
  have hlog2 : Real.log 2 ≤ (1:ℝ) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hh := hbound (diskLevel d) hx
  rw [abs_of_nonpos (Real.log_nonpos hxpos.le hxle)] at hh
  calc
    _ ≤ |M (diskLevel d)| := le_abs_self _
    _ ≤ C*(1-Real.log (1-|diskLevel d|)) := hh
    _ ≤ C*(2*(1-Real.log (1-|d|))) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = (2*C)*(1-Real.log (1-|d|)) := by ring

lemma diameter_power_exp (N : ℕ) (d : ℝ) (hd : |d| < 1) :
    |d|^N ≤ Real.exp (-(N:ℝ)*(1-|d|)) := by
  have hh := Real.add_one_le_exp (-(1-|d|))
  have hb : |d| ≤ Real.exp (-(1-|d|)) := by linarith
  calc
    _ ≤ (Real.exp (-(1-|d|)))^N := pow_le_pow_left₀ (abs_nonneg d) hb N
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma weighted_exponential (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 0 ≤ s) :
    s*Real.exp (-(N:ℝ)*s) ≤ (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh := Real.mul_exp_neg_le_exp_neg_one ((N:ℝ)*s)
  have he : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  simp only [neg_mul] at *
  rw [← one_div]
  apply (le_div_iff₀ hn).mpr
  nlinarith

end HarperSquare.ProveResults



