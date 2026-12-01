import HarperSquare.ProveResults.RateAnalyticIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def complexDiskLevel (d : ℂ) : ℂ := 2*d/(1+d^2)

lemma complexDiskLevel_denominator (d : ℂ) (hd : ‖d‖ < 1) : 1+d^2 ≠ 0 := by
  intro hh
  have he : d^2 = -1 := by linear_combination hh
  have hn := congrArg norm he
  simp only [norm_pow, norm_neg, norm_one] at hn
  nlinarith [norm_nonneg d]

lemma complexDiskLevel_real (d : ℝ) : complexDiskLevel (d:ℂ) = (diskLevel d:ℝ) := by
  unfold complexDiskLevel diskLevel
  push_cast
  rfl

lemma complexDiskLevel_im (d : ℂ) :
    (complexDiskLevel d).im = 2*d.im*(1-Complex.normSq d)/Complex.normSq (1+d^2) := by
  unfold complexDiskLevel
  rw [Complex.div_im]
  congr 1
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  norm_num <;> ring

/-- Proposition 9.1, Step 1: the disk maps into the slit level plane. -/
lemma complexDiskLevel_slit (d : ℂ) (hd : ‖d‖ < 1) :
    complexDiskLevel d ∈ Preprint.slitPlane := by
  by_cases hi : d.im = 0
  · have he : d = (d.re:ℂ) := by apply Complex.ext <;> simp [hi]
    have hreal : |d.re| < 1 := (Complex.abs_re_le_norm d).trans_lt hd
    have hx := diskLevel_mem d.re hreal
    rw [he, complexDiskLevel_real]
    exact Or.inr (by simpa only [Complex.ofReal_re] using abs_lt.mpr hx)
  · apply Or.inl
    rw [complexDiskLevel_im]
    apply div_ne_zero
    · apply mul_ne_zero (mul_ne_zero (by norm_num) hi)
      have hn : Complex.normSq d < 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg d]
      linarith
    · exact (Complex.normSq_pos.mpr (complexDiskLevel_denominator d hd)).ne'

def referenceDiscriminant (z : ℂ) (θ : ℝ) : ℂ := 1-z^2*(Real.sin θ:ℂ)^2

lemma referenceDiscriminant_parts (z : ℂ) (θ : ℝ) :
    (referenceDiscriminant z θ).re = 1-(z.re^2-z.im^2)*(Real.sin θ)^2 ∧
    (referenceDiscriminant z θ).im = -2*z.re*z.im*(Real.sin θ)^2 := by
  constructor <;> simp only [referenceDiscriminant, pow_two, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> ring

lemma referenceDiscriminant_slit (z : ℂ) (hz : z ∈ Preprint.slitPlane) (θ : ℝ) :
    referenceDiscriminant z θ ∈ Complex.slitPlane := by
  change 0 < (referenceDiscriminant z θ).re ∨ (referenceDiscriminant z θ).im ≠ 0
  by_cases hi : (referenceDiscriminant z θ).im = 0
  · left
    rw [(referenceDiscriminant_parts z θ).1]
    have hm : z.re*z.im*(Real.sin θ)^2 = 0 := by
      rw [(referenceDiscriminant_parts z θ).2] at hi
      nlinarith
    rcases mul_eq_zero.mp hm with h | h
    · rcases mul_eq_zero.mp h with hr | hi
      · rw [hr]
        nlinarith [mul_nonneg (sq_nonneg z.im) (sq_nonneg (Real.sin θ))]
      · have hzr : |z.re| < 1 := by
          rcases hz with hbad | hgood
          · exact False.elim (hbad hi)
          · exact hgood
        have hs : (Real.sin θ)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
        have hp := mul_le_mul_of_nonneg_left hs (sq_nonneg z.re)
        rw [hi]
        nlinarith [sq_abs z.re, abs_nonneg z.re]
    · nlinarith
  · exact Or.inr hi

lemma sqrt_re_positive_on_slit (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  have hn := Complex.abs_re_le_norm z
  have hs : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  change 0 < z.re ∨ z.im ≠ 0 at hz
  rcases hz with hr | hi
  · nlinarith [norm_nonneg z]
  · have hp : 0 < z.im^2 := sq_pos_of_ne_zero hi
    nlinarith [le_abs_self (-z.re), abs_neg z.re, norm_nonneg z]

end HarperSquare.ProveResults

