import HarperSquare.LayerProofs.LaurentMean
import HarperSquare.Clock

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex
namespace HarperSquare.LayerProofs

theorem control_ne_zero (w : ℂ) (hw : w ≠ 1) (hm : w ≠ -1) : control w ≠ 0 := by
  have h1 : 1+w ≠ 0 := by intro h; apply hm; linear_combination h
  have h2 : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero h1) h2

theorem r_control (w : ℂ) (hw : w ≠ 1) (hm : w ≠ -1) :
    r (control w) = 4*Complex.I*w/(1-w^2) := by
  have h1 : 1+w ≠ 0 := by intro h; apply hm; linear_combination h
  have h2 : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [show 1-w^2 = (1-w)*(1+w) by ring]
  simp only [r,control,mul_inv_rev,div_inv_eq_mul,Complex.inv_I]
  field_simp [h1,h2]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem r_control_ne_zero (w : ℂ) (h0 : w ≠ 0) (hw : w ≠ 1) (hm : w ≠ -1) :
    r (control w) ≠ 0 := by
  rw [r_control w hw hm]
  apply div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h0)
  rw [show 1-w^2 = (1-w)*(1+w) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hw.symm) (by intro h; apply hm; linear_combination h)

theorem phase_real_imag (k : ℝ) : phase k = (Real.cos k:ℂ)+(Real.sin k:ℂ)*Complex.I := by
  simpa only [phase,← Complex.ofReal_cos,← Complex.ofReal_sin] using Complex.exp_mul_I (k:ℂ)

theorem phase_running_nonstops (k : ℝ) (hk : Real.sin k ≠ 0) :
    phase (-k) ≠ 1 ∧ phase (-k) ≠ -1 := by
  have him : (phase (-k)).im = -Real.sin k := by
    rw [phase_real_imag]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,Real.sin_neg]
  constructor <;> intro he <;> have hh := congrArg Complex.im he <;>
    simp only [him,Complex.one_im,Complex.neg_im,neg_zero,neg_eq_zero] at hh <;> exact hk hh

theorem control_phase_running (k : ℝ) (hk : Real.sin k ≠ 0) :
    control (phase (-k)) = (rapidity k:ℂ) := by
  have hphase := (phase_running_nonstops k hk).1
  have hs : Real.sin (k/2) ≠ 0 := by
    intro he
    apply hk
    rw [show k = 2*(k/2) by ring,Real.sin_two_mul,he]
    ring
  have hsC : (Real.sin (k/2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hden : 1-phase (-k) ≠ 0 := sub_ne_zero.mpr hphase.symm
  have htrig : (Real.sin (k/2):ℂ)^2+(Real.cos (k/2):ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (k/2)
  unfold control rapidity
  rw [Complex.ofReal_div]
  apply (div_eq_div_iff hden hsC).mpr
  rw [phase_real_imag]
  simp only [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  have hk2 : 2*(k/2) = k := by ring
  have hsin := Real.sin_two_mul (k/2)
  have hcos := Real.cos_two_mul (k/2)
  rw [hk2] at hsin hcos
  rw [hsin,hcos]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_one]
  linear_combination 2*(Real.cos (k/2):ℂ)*htrig-
    2*(Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)^2*Complex.I_sq

end HarperSquare.LayerProofs
