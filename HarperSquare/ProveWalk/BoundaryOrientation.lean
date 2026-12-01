import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! Proposition 7.3 Step 3: the Cauchy--Riemann boundary
calculation. If w'= -i*w/c at a unit boundary point and the disk is below
it, the real elapsed-time speed c is positive. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma boundary_vertical_derivative (w : ℂ → ℂ) (s : ℂ) (c : ℝ)
    (hd : HasDerivAt w (-Complex.I*w s/(c:ℂ)) s) :
    HasDerivAt (fun r : ℝ => w (s+(r:ℂ)*Complex.I)) ((c⁻¹:ℝ) • w s) 0 := by
  have hin : HasDerivAt (fun r : ℝ => s+(r:ℂ)*Complex.I) Complex.I 0 := by
    have hid : HasDerivAt (fun r : ℝ => (r:ℂ)) (1:ℂ) 0 := by
      simpa only [id_eq,Complex.ofReal_one] using! (hasDerivAt_id (0:ℝ)).ofReal_comp
    simpa only [one_mul] using! (hid.mul_const Complex.I).const_add s
  have hd' : HasDerivAt w (-Complex.I*w s/(c:ℂ)) (s+((0:ℝ):ℂ)*Complex.I) := by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hd
  have hcomp := hd'.scomp 0 hin
  have he : Complex.I • (-Complex.I*w s/(c:ℂ)) = (c⁻¹:ℝ) • w s := by
    simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
    rw [div_eq_mul_inv]
    ring_nf
    simp
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,he] using! hcomp

lemma upper_boundary_speed_positive (w : ℂ → ℂ) (s : ℂ) (c : ℝ) (hc : c ≠ 0)
    (hw : ‖w s‖ = 1) (hd : HasDerivAt w (-Complex.I*w s/(c:ℂ)) s)
    (hinside : ∀ᶠ r : ℝ in 𝓝[<] 0, ‖w (s+(r:ℂ)*Complex.I)‖ < 1) : 0 < c := by
  have hN : HasDerivAt (fun r : ℝ => ‖w (s+(r:ℂ)*Complex.I)‖^2) (2/c) 0 := by
    convert (boundary_vertical_derivative w s c hd).norm_sq using 1
    simp only [Complex.ofReal_zero,zero_mul,add_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,one_pow]
    ring
  have hn : 0 ≤ 2/c := by
    apply ge_of_tendsto hN.tendsto_slope_zero_left
    filter_upwards [hinside,self_mem_nhdsWithin] with r hr hr0
    have hrneg : r < 0 := hr0
    have hs : ‖w (s+(r:ℂ)*Complex.I)‖^2-1 ≤ 0 := by
      nlinarith [norm_nonneg (w (s+(r:ℂ)*Complex.I))]
    simpa only [zero_add,Complex.ofReal_zero,zero_mul,add_zero,hw,one_pow,smul_eq_mul] using
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hrneg.le) hs
  by_contra h
  have hcneg : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
  exact not_le_of_gt (div_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) hcneg) hn

end HarperSquare.ProveWalk
