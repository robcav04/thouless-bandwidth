import HarperSquare.ProveExamples.Elementary

noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.ProveExamples

/-- Algebra of the upper unit-circle point and its Cayley coordinate,
exactly the pointwise calculation in Example 3.3. -/
theorem upper_circle_data (y d : ℝ) (hd : 0 < d) (hs : d^2 = 1-y^2) :
    let u : ℂ := (y:ℂ)+Complex.I*d
    let w : ℂ := -Complex.I*y/(1+d:ℝ)
    ‖u‖ = 1 ∧ 0 < u.im ∧ hop u = (2*y:ℝ) ∧
    layerMultiplier u = w ∧ w.re = 0 ∧ w.im = -y/(1+d) ∧
    ‖w‖ < 1 ∧ 2*w.im/(1+‖w‖^2) = -y ∧
    (1-‖w‖^2)/(1+‖w‖^2) = d := by
  let u : ℂ := (y:ℂ)+Complex.I*d
  let w : ℂ := -Complex.I*y/(1+d:ℝ)
  have hd1 : 0 < 1+d := by linarith
  have hdC : (1+d:ℂ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq]
    simp [u, Complex.normSq, Complex.mul_re, Complex.mul_im]
    nlinarith
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hsc : (d:ℂ)^2 = 1-(y:ℂ)^2 := by exact_mod_cast hs
  have hui : u⁻¹ = (y:ℂ)-Complex.I*d := by
    rw [← one_div]
    apply (div_eq_iff hu0).mpr
    dsimp [u]
    linear_combination -hsc+(d:ℂ)^2*Complex.I_sq
  have hup : u+Complex.I ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp [u] at hh
    linarith
  have hmult : layerMultiplier u = w := by
    dsimp [layerMultiplier, w]
    simp only [Complex.ofReal_add, Complex.ofReal_one]
    apply (div_eq_div_iff hup hdC).mpr
    dsimp [u]
    linear_combination Complex.I*hsc+(y:ℂ)*(1+d)*Complex.I_sq
  have hw_eq : w = Complex.I*((-y/(1+d):ℝ):ℂ) := by
    dsimp [w]
    push_cast
    ring
  have hwr : w.re=0 := by
    rw [hw_eq]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self]
  have hwi : w.im = -y/(1+d) := by
    rw [hw_eq]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hn : ‖w‖^2 = y^2/(1+d)^2 := by
    rw [hw_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [abs_div, abs_neg, div_pow, sq_abs]
  have hn' : ‖w‖^2 = (1-d)/(1+d) := by
    rw [hn]
    field_simp
    nlinarith
  have hw : ‖w‖ < 1 := by
    have hnlt : ‖w‖^2 < 1 := by
      rw [hn', div_lt_one hd1]
      linarith
    nlinarith [norm_nonneg w]
  refine ⟨hu, by simpa [u] using hd, ?_, hmult, hwr, hwi, hw, ?_, ?_⟩
  · rw [hop, hui]
    try dsimp [u]
    push_cast
    ring
  · rw [hwi, hn']
    field_simp
    <;> ring
  · rw [hn']
    field_simp
    <;> ring

end HarperSquare.ProveExamples
