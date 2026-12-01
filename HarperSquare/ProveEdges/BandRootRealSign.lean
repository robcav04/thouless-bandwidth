import HarperSquare.ProveEdges.BandRootReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set
namespace HarperSquare.ProveEdges

lemma same_square_of_re_product_pos (a b : ℂ) (hs : a^2 = b^2)
    (hp : 0 < a.re*b.re) : a = b := by
  have hf : (a-b)*(a+b) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have hi := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hi
    have hi' : a.re = -b.re := by linarith
    rw [hi'] at hp
    nlinarith [sq_nonneg b.re]

/-- The branch asymptotic to z has the sign of Re z in its real part.
At the quadratic touch this selects the branch along the vertical
energy ray, exactly as in Proposition 9.2, Step 2e. -/
lemma bandRoot_re_product_pos (z : ℂ) (hz : z ∈ exteriorComplex) (hr : z.re ≠ 0) :
    0 < z.re*(bandRoot z).re := by
  by_cases hi : z.im = 0
  · have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
    have ho : 1 < |z.re| := hz.resolve_left (not_not.mpr hi)
    have hs : 0 < Real.sqrt (z.re^2-1) := Real.sqrt_pos.mpr (by
      have hsq := (sq_lt_sq₀ zero_le_one (abs_nonneg z.re)).mpr ho
      rw [sq_abs] at hsq
      nlinarith)
    rw [← he, bandRoot_real_exterior z.re ho, Complex.ofReal_re, Complex.ofReal_re]
    rcases hr.lt_or_gt with hn | hp
    · simp only [realSign, if_neg (not_lt.mpr hn.le), if_pos hn]
      nlinarith [mul_pos_of_neg_of_neg hn (neg_neg_of_pos hs)]
    · simp only [realSign, if_pos hp, one_mul]
      exact mul_pos hp hs
  · have hri := bandRoot_im_ne_zero z hi
    have hratio : 0 < z.im/(bandRoot z).im := by
      rcases lt_or_gt_of_ne hi with hn | hp
      · exact div_pos_of_neg_of_neg hn (bandRoot_lower_im_neg z hn)
      · exact div_pos hp (bandRoot_upper_im_pos z hp)
    have hh := congrArg Complex.im (bandRoot_sq z (exteriorComplex_ne_zero z hz))
    simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, sub_zero] at hh
    have he : (bandRoot z).re = z.re*z.im/(bandRoot z).im := by
      apply (eq_div_iff hri).mpr
      nlinarith only [hh]
    rw [he]
    have hp := mul_pos (sq_pos_of_ne_zero hr) hratio
    convert hp using 1 <;> ring

end HarperSquare.ProveEdges
