import HarperSquare.Supplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open Matrix Polynomial
open scoped ComplexConjugate
namespace HarperSquare.ExampleProofs

/-- The cleared trace in the half-flux example, before any division in momentum. -/
theorem two_row_trace (u z : ℂ) :
    (ordered (rowOver (-1) u z (-1)) 2).trace =
      (u+u⁻¹)^2*(z^2+z⁻¹^2)+2*(u^2-u⁻¹^2) := by
  norm_num [ordered,rowOver,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
    div_eq_mul_inv]
  ring

theorem clock_positive (k x : ℝ) (hx : |x| < 1) :
    0 < 1+x*Real.cos k-x^2*Real.sin k^2/4 := by
  have hxc : -|x| ≤ x*Real.cos k := by
    have hh : |x*Real.cos k| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one k)
    exact (abs_le.mp hh).1
  have hp : 0 < 1+x*Real.cos k/2-|x|/2 := by linarith
  have hq : 0 < 1+x*Real.cos k/2+|x|/2 := by linarith [abs_nonneg x]
  have he : (1+x*Real.cos k/2-|x|/2)*(1+x*Real.cos k/2+|x|/2) =
      1+x*Real.cos k-x^2*Real.sin k^2/4 := by
    nlinarith [sq_abs x,congrArg (fun a : ℝ => x^2*a) (Real.sin_sq_add_cos_sq k)]
  rw [← he]
  exact mul_pos hp hq

theorem rapidity_algebra (k : ℝ) (hk : Real.sin k ≠ 0) :
    rapidity k+(rapidity k)⁻¹=2/Real.sin k ∧
      (rapidity k)^2-(rapidity k)⁻¹^2=(2/Real.sin k)^2*Real.cos k := by
  have hs : Real.sin k=2*Real.sin (k/2)*Real.cos (k/2) := by
    convert Real.sin_two_mul (k/2) using 1 <;> ring
  have hc : Real.cos k=Real.cos (k/2)^2-Real.sin (k/2)^2 := by
    have hh := Real.cos_two_mul (k/2)
    rw [show 2*(k/2)=k by ring] at hh
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  have hsn : Real.sin (k/2) ≠ 0 := by intro h; simp [h] at hs; exact hk hs
  have hcn : Real.cos (k/2) ≠ 0 := by intro h; simp [h] at hs; exact hk hs
  have hplus : rapidity k+(rapidity k)⁻¹=2/Real.sin k := by
    unfold rapidity
    rw [hs]
    field_simp [hsn,hcn]
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  have hminus : rapidity k-(rapidity k)⁻¹=2*Real.cos k/Real.sin k := by
    unfold rapidity
    rw [hs,hc]
    field_simp [hsn,hcn]
    <;> ring
  refine ⟨hplus,?_⟩
  calc
    _ = (rapidity k+(rapidity k)⁻¹)*(rapidity k-(rapidity k)⁻¹) := by ring
    _ = (2/Real.sin k)*(2*Real.cos k/Real.sin k) := by rw [hplus,hminus]
    _ = _ := by ring

theorem unit_square_slope (z : ℂ) (hz : ‖z‖=1) (a r : ℝ)
    (ha : (z^2).re=a) :
    |((2*Complex.I*(r:ℂ)^2*(z^2-z⁻¹^2))⁻¹).re| =
      (4*r^2*Real.sqrt (1-a^2))⁻¹ := by
  have hzi : z⁻¹^2=conj (z^2) := by rw [Complex.inv_eq_conj hz]; simp
  have he : 2*Complex.I*(r:ℂ)^2*(z^2-z⁻¹^2) =
      ((-4*r^2*(z^2).im : ℝ):ℂ) := by
    rw [hzi]
    rw [← Complex.ofReal_pow]
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im] <;> norm_num <;> ring
  have hh : a^2+(z^2).im^2=1 := by
    have hn := Complex.sq_norm (z^2)
    rw [norm_pow,hz] at hn
    simp only [one_pow,Complex.normSq_apply,ha] at hn
    nlinarith
  have hs : Real.sqrt (1-a^2)=|(z^2).im| := by
    rw [show 1-a^2=(z^2).im^2 by nlinarith,Real.sqrt_sq_eq_abs]
  rw [he,← Complex.ofReal_inv,Complex.ofReal_re,hs]
  simp [abs_inv,abs_mul,abs_of_nonneg (sq_nonneg r)]

end HarperSquare.ExampleProofs
