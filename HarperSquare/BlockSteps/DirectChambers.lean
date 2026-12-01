import HarperSquare.BlockSteps.AxialDeterminant
import HarperSquare.BlockSteps.CutIdentification

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Polynomial
namespace HarperSquare.BlockSteps

/-- Proposition 2.1: direct two-twist determinant expansion, signed
straight cycles and the printed diagonal/cyclic identification of P. -/
theorem chambers_direct (f : Flux) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
        phase ((f.q:ℝ)*b)-(phase ((f.q:ℝ)*b))⁻¹ := by
  obtain ⟨b0,hb0,hcut,_⟩ := opposite_axial_cut f
  have hconstant := axial_determinant_constant f 0 b0 (E:ℂ)
  rw [hcut,hb0] at hconstant
  simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,inv_neg,inv_one] at hconstant
  have hm : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) := by
    simpa only [Complex.ofRealHom_eq_coe] using eval_map_apply (p := P f) Complex.ofRealHom E
  rw [hm] at hconstant
  have hmain := axial_determinant_constant f a b (E:ℂ)
  linear_combination hmain - hconstant

end HarperSquare.BlockSteps
