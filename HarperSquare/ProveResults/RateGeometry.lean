import HarperSquare.ProveResults.CylinderCoordinates
import HarperSquare.PreprintSpectral

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def diskLevel (d : ℝ) : ℝ := 2*d/(1+d^2)

lemma diskLevel_mem (d : ℝ) (hd : |d| < 1) : diskLevel d ∈ band := by
  have hp : 0 < 1+d^2 := by positivity
  have hdm : -1 < d := (abs_lt.mp hd).1
  have hdp : d < 1 := (abs_lt.mp hd).2
  have hs₁ : 0 < (1+d)^2 := sq_pos_of_pos (by linarith)
  have hs₂ : 0 < (1-d)^2 := sq_pos_of_pos (by linarith)
  rw [band, mem_Ioo]
  unfold diskLevel
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith [sq_abs d]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith [sq_abs d]

lemma diskLevel_hasDerivAt (d : ℝ) :
    HasDerivAt diskLevel (2*(1-d^2)/(1+d^2)^2) d := by
  have hh := ((hasDerivAt_id d).const_mul 2).div
    ((hasDerivAt_const d (1:ℝ)).add ((hasDerivAt_id d).pow 2))
    (show 1+d^2 ≠ 0 by positivity)
  convert hh using 1
  · funext x; rfl
  · dsimp
    ring

lemma diskLevel_weight (d : ℝ) (hd : |d| < 1) :
    Real.sqrt (1-(diskLevel d)^2) = (1-d^2)/(1+d^2) := by
  have hp : 0 < 1+d^2 := by positivity
  have hn : 0 < 1-d^2 := by nlinarith [sq_abs d, abs_nonneg d]
  have he : 1-(diskLevel d)^2 = ((1-d^2)/(1+d^2))^2 := by
    unfold diskLevel
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg hn.le hp.le)]

lemma diskLevel_abs (d : ℝ) : |diskLevel d| = 2*|d|/(1+d^2) := by
  simp only [diskLevel, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (show 0 < 1+d^2 by positivity)]

/-- Equation (9.5), the two endpoint scales on the disk diameter. -/
lemma diskLevel_scales (d : ℝ) (hd : |d| < 1) :
    1-|diskLevel d| = (1-|d|)^2/(1+d^2) ∧
    1-|d| ≤ Real.sqrt (1-(diskLevel d)^2) ∧
    Real.sqrt (1-(diskLevel d)^2) ≤ 2*(1-|d|) ∧
    0 < 2*(1-d^2)/(1+d^2)^2 ∧
    2*(1-d^2)/(1+d^2)^2 ≤ 4*(1-|d|) := by
  have hp : 0 < 1+d^2 := by positivity
  have hs : 0 < 1-|d| := by linarith
  have ha : d^2 ≤ |d| := by nlinarith [abs_nonneg d, sq_abs d]
  have hn : 0 < 1-d^2 := by nlinarith [sq_abs d, abs_nonneg d]
  have hw₁ : 1-|d| ≤ (1-d^2)/(1+d^2) := by
    apply (le_div_iff₀ hp).mpr
    have hh := mul_nonneg (abs_nonneg d) (show 0 ≤ |d|-d^2 from sub_nonneg.mpr ha)
    nlinarith [sq_abs d]
  have hw₂ : (1-d^2)/(1+d^2) ≤ 2*(1-|d|) := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_nonneg (sq_nonneg d) (show 0 ≤ 1-|d| from hs.le)
    nlinarith [sq_abs d, sq_nonneg (1-|d|)]
  refine ⟨?_, ?_, ?_, by positivity, ?_⟩
  · rw [diskLevel_abs]
    field_simp
    nlinarith [sq_abs d]
  · rw [diskLevel_weight d hd]; exact hw₁
  · rw [diskLevel_weight d hd]; exact hw₂
  · calc
      2*(1-d^2)/(1+d^2)^2 = 2*((1-d^2)/(1+d^2))/(1+d^2) := by field_simp
      _ ≤ 2*((1-d^2)/(1+d^2)) := by
        apply (div_le_iff₀ hp).mpr
        exact le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ ≤ 4*(1-|d|) := by linarith

lemma diskLevel_image : diskLevel '' Ioo (-1:ℝ) 1 = band := by
  apply Subset.antisymm
  · rintro x ⟨d,hd,rfl⟩
    exact diskLevel_mem d (abs_lt.mpr hd)
  · intro x hx
    have hs : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    let r := Real.sqrt (1-x^2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = 1-x^2 := Real.sq_sqrt hs.le
    have hp : 0 < 1+r := by positivity
    refine ⟨x/(1+r),?_,?_⟩
    · apply abs_lt.mp
      rw [abs_div, abs_of_pos hp]
      apply (div_lt_iff₀ hp).mpr
      have hax : |x| < 1 := abs_lt.mpr hx
      linarith
    · unfold diskLevel
      field_simp
      linear_combination -x*hr2

lemma diskLevel_injective : InjOn diskLevel (Ioo (-1:ℝ) 1) := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1:ℝ) 1)
  · intro d hd
    exact (diskLevel_hasDerivAt d).continuousAt.continuousWithinAt
  · intro d hd
    rw [interior_Ioo] at hd
    rw [(diskLevel_hasDerivAt d).deriv]
    exact (diskLevel_scales d (abs_lt.mpr hd)).2.2.2.1

end HarperSquare.ProveResults


