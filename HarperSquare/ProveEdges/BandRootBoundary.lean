import HarperSquare.ProveEdges.BandRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Complex ComplexOrder Set Filter
namespace HarperSquare.ProveEdges

lemma same_square_of_im_product_pos (a b : ℂ) (hs : a^2 = b^2)
    (hp : 0 < a.im*b.im) : a = b := by
  have hf : (a-b)*(a+b) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.zero_im] at hi
    have hi' : a.im = -b.im := by linarith
    rw [hi'] at hp
    nlinarith [sq_nonneg b.im]

lemma continuous_nonzero_sign_preconnected {X : Type*} [TopologicalSpace X]
    (h : X → ℝ) (s : Set X) (hs : IsPreconnected s) (hc : ContinuousOn h s)
    (hn : ∀ x ∈ s, h x ≠ 0) (a : X) (ha : a ∈ s) :
    (0 < h a → ∀ x ∈ s, 0 < h x) ∧ (h a < 0 → ∀ x ∈ s, h x < 0) := by
  constructor
  · intro hp x hx
    by_contra hh
    have hz := hs.intermediate_value hx ha hc (show (0:ℝ) ∈ Icc (h x) (h a) by
      exact ⟨le_of_not_gt hh, hp.le⟩)
    obtain ⟨y, hy, hy0⟩ := hz
    exact hn y hy hy0
  · intro hp x hx
    by_contra hh
    have hz := hs.intermediate_value ha hx hc (show (0:ℝ) ∈ Icc (h a) (h x) by
      exact ⟨hp.le, le_of_not_gt hh⟩)
    obtain ⟨y, hy, hy0⟩ := hz
    exact hn y hy hy0

lemma bandRoot_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) : (bandRoot z).im ≠ 0 := by
  intro he
  have hne : z ≠ 0 := by intro h; exact hz (by rw [h]; simp)
  have hs := bandRoot_sq z hne
  have hr := congrArg Complex.re hs
  have hi := congrArg Complex.im hs
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, he, zero_mul, mul_zero, add_zero, sub_zero] at hr hi
  have hp : z.re*z.im = 0 := by nlinarith only [hi]
  have hzr := (mul_eq_zero.mp hp).resolve_right hz
  rw [hzr] at hr
  nlinarith [sq_nonneg (bandRoot z).re, sq_nonneg z.im]

lemma bandRoot_at_I : bandRoot Complex.I = Complex.I*(Real.sqrt 2:ℂ) := by
  have hs : Complex.sqrt (2:ℂ) = (Real.sqrt 2:ℂ) := by
    simpa using Complex.sqrt_of_nonneg (by norm_num : (0:ℂ) ≤ 2)
  have harg : (1:ℂ)-(Complex.I⁻¹)^2 = 2 := by simp [Complex.inv_I, Complex.I_sq]; ring
  rw [bandRoot, harg, hs]

lemma bandRoot_at_neg_I : bandRoot (-Complex.I) = -Complex.I*(Real.sqrt 2:ℂ) := by
  have hs : Complex.sqrt (2:ℂ) = (Real.sqrt 2:ℂ) := by
    simpa using Complex.sqrt_of_nonneg (by norm_num : (0:ℂ) ≤ 2)
  have harg : (1:ℂ)-((-Complex.I)⁻¹)^2 = 2 := by simp [Complex.inv_I, Complex.I_sq]; ring
  rw [bandRoot, harg, hs]

lemma bandRoot_upper_im_pos (z : ℂ) (hz : 0 < z.im) : 0 < (bandRoot z).im := by
  have hc : ContinuousOn (fun w : ℂ => (bandRoot w).im) {w : ℂ | 0 < w.im} := by
    intro w hw
    exact Complex.continuous_im.continuousAt.comp
      (bandRoot_analytic w (Or.inl hw.ne')).continuousAt |>.continuousWithinAt
  have hp : 0 < (bandRoot Complex.I).im := by
    rw [bandRoot_at_I]
    simpa using Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  exact (continuous_nonzero_sign_preconnected _ _ (convex_halfSpace_im_gt 0).isPreconnected hc
    (fun w hw => bandRoot_im_ne_zero w hw.ne') Complex.I (by simp)).1 hp z hz

lemma bandRoot_lower_im_neg (z : ℂ) (hz : z.im < 0) : (bandRoot z).im < 0 := by
  have hc : ContinuousOn (fun w : ℂ => (bandRoot w).im) {w : ℂ | w.im < 0} := by
    intro w hw
    exact Complex.continuous_im.continuousAt.comp
      (bandRoot_analytic w (Or.inl hw.ne)).continuousAt |>.continuousWithinAt
  have hp : (bandRoot (-Complex.I)).im < 0 := by
    rw [bandRoot_at_neg_I]
    simpa using neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  exact (continuous_nonzero_sign_preconnected _ _ (convex_halfSpace_im_lt 0).isPreconnected hc
    (fun w hw => bandRoot_im_ne_zero w hw.ne) (-Complex.I) (by simp)).2 hp z hz

end HarperSquare.ProveEdges
