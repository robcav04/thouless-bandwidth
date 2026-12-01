import HarperSquare.ProveEdges.EnergyContour
import Mathlib.Analysis.Complex.SqrtDeriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Set Filter Complex
namespace HarperSquare.ProveEdges

def exteriorComplex : Set ℂ := {z | z.im ≠ 0 ∨ 1 < |z.re|}

/-- The branch R_B(z)~z in Proposition 9.2, Step 1. This expression
places its principal square root off the negative real cut. -/
def bandRoot (z : ℂ) : ℂ := z*Complex.sqrt (1-(z⁻¹)^2)

lemma exteriorComplex_ne_zero (z : ℂ) (hz : z ∈ exteriorComplex) : z ≠ 0 := by
  intro he
  subst z
  simp [exteriorComplex] at hz
  norm_num at hz

lemma bandRoot_argument_slit (z : ℂ) (hz : z ∈ exteriorComplex) :
    1-(z⁻¹)^2 ∈ Complex.slitPlane := by
  let u := z⁻¹
  by_cases hr : u.re = 0
  · left
    change 0 < (1-u^2).re
    simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hr, zero_mul]
    nlinarith [sq_nonneg u.im]
  · by_cases hi : u.im = 0
    · have hzi : z.im = 0 := by
        have he : z = u⁻¹ := by simp [u]
        rw [he, Complex.inv_im, hi]
        simp
      have hzr : 1 < |z.re| := hz.resolve_left (not_not.mpr hzi)
      have hzn : 1 < ‖z‖ := by
        have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hzi]
        rw [he, Complex.norm_real, Real.norm_eq_abs]
        exact hzr
      have hun : ‖u‖ < 1 := by
        rw [show u = z⁻¹ from rfl, norm_inv]
        exact (inv_lt_one₀ (norm_pos_iff.mpr (exteriorComplex_ne_zero z hz))).mpr hzn
      have hur : |u.re| < 1 := (Complex.abs_re_le_norm u).trans_lt hun
      left
      change 0 < (1-u^2).re
      simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hi, mul_zero, sub_zero]
      have hh := abs_lt.mp hur
      nlinarith [mul_pos (by linarith : 0 < 1-u.re) (by linarith : 0 < 1+u.re)]
    · right
      change (1-u^2).im ≠ 0
      simp only [Complex.sub_im, Complex.one_im, pow_two, Complex.mul_im]
      intro he
      apply mul_ne_zero hr hi
      nlinarith only [he]

lemma bandRoot_analytic (z : ℂ) (hz : z ∈ exteriorComplex) : AnalyticAt ℂ bandRoot z := by
  change AnalyticAt ℂ (fun w : ℂ => w*Complex.sqrt (1-(w⁻¹)^2)) z
  have hinner : AnalyticAt ℂ (fun w : ℂ => 1-(w⁻¹)^2) z :=
    analyticAt_const.sub ((analyticAt_id.inv (exteriorComplex_ne_zero z hz)).pow 2)
  have hs : AnalyticAt ℂ Complex.sqrt (1-(z⁻¹)^2) :=
    Complex.differentiableOn_sqrt.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds (bandRoot_argument_slit z hz))
  exact analyticAt_id.mul (hs.comp (f := fun w : ℂ => 1-(w⁻¹)^2) hinner)

lemma bandRoot_sq (z : ℂ) (hz : z ≠ 0) : (bandRoot z)^2 = z^2-1 := by
  have hs (w : ℂ) : Complex.sqrt w^2 = w :=
    Complex.cpow_nat_inv_pow w (by decide : (2:ℕ) ≠ 0)
  rw [bandRoot, mul_pow, hs]
  field_simp
  <;> ring

lemma bandRoot_ne_zero (z : ℂ) (hz : z ∈ exteriorComplex) : bandRoot z ≠ 0 := by
  intro he
  have hs := bandRoot_sq z (exteriorComplex_ne_zero z hz)
  rw [he, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hs
  have hf : (z-1)*(z+1) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp hf with h | h
  · have he : z = 1 := sub_eq_zero.mp h
    subst z
    simpa [exteriorComplex] using hz
  · have he : z = -1 := by linear_combination h
    subst z
    simpa [exteriorComplex] using hz

end HarperSquare.ProveEdges
