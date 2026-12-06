import HarperSquare.EnergyAlgebra
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Matrix Polynomial
namespace HarperSquare.ExampleProofs

theorem exchange_four_weights (a b c d ζ : ℂ) (C S : ℝ)
    (hS : S ≠ 0) (hζ : ‖ζ‖=1)
    (hfirst : -Complex.I*c=ζ*a) (hlast : -Complex.I*b=ζ*d)
    (hsecond_a : -(C:ℂ)*a-Complex.I*S*d=ζ^2*a)
    (hsecond_d : -(C:ℂ)*d-Complex.I*S*a=ζ^2*d)
    (hn : ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2=1) :
    ‖a‖^2=1/4 ∧ ‖b‖^2=1/4 ∧ ‖c‖^2=1/4 ∧ ‖d‖^2=1/4 := by
  have hs : Complex.I*(S:ℂ)*(a^2-d^2)=0 := by
    linear_combination d*hsecond_a-a*hsecond_d
  have he : a^2=d^2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hs).resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hS)))
  have had : ‖a‖=‖d‖ := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h | h <;> simp [h]
  have hca : ‖c‖=‖a‖ := by
    simpa [norm_mul,hζ] using congrArg norm hfirst
  have hbd : ‖b‖=‖d‖ := by
    simpa [norm_mul,hζ] using congrArg norm hlast
  rw [hca,hbd,had] at hn
  have hd : ‖d‖^2=1/4 := by linarith
  exact ⟨by simpa [had] using hd, by simpa [hbd] using hd,
    by simpa [hca,had] using hd, hd⟩

theorem cube_root_data (a : ℂ) (ha : IsPrimitiveRoot a 3) :
    a ≠ 0 ∧ a^2 = -a-1 ∧ a^3 = 1 ∧ a⁻¹ = a^2 := by
  have h0 : a ≠ 0 := ha.ne_zero (by decide)
  have h3 := ha.pow_eq_one
  have hs := ha.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hs
  have h2 : a^2 = -a-1 := by linear_combination hs
  refine ⟨h0, h2, h3, ?_⟩
  apply mul_left_cancel₀ h0
  simp [← pow_succ', h3, h0]

theorem three_balanced_trace (a u : ℂ) (ha : IsPrimitiveRoot a 3) (hu : u ≠ 0) :
    (ordered (fun j => rowOver a u a⁻¹ (-1) j) 3).trace =
      6*(u+u⁻¹)-(u+u⁻¹)^3 := by
  obtain ⟨ha0, ha2, ha3, hai⟩ := cube_root_data a ha
  have ha4 : a^4 = a := by rw [show 4=3+1 from rfl, pow_add, ha3]; ring
  have ha5 : a^5 = a^2 := by rw [show 5=3+2 from rfl, pow_add, ha3]; ring
  have ha6 : a^6 = 1 := by rw [show 6=3*2 from rfl, pow_mul, ha3]; ring
  simp [ordered, rowOver, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]
  field_simp [ha0, hu]
  ring_nf
  simp only [ha6, ha5, ha4, ha3, ha2]
  ring

end HarperSquare.ExampleProofs
