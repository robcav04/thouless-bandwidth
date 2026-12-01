import HarperSquare.ProveSiteRes.MagneticLaw

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

theorem real_to_complex : algebraMap ℝ ℂ = Complex.ofRealHom := by ext x; rfl

theorem block_chambers_cosine (f : Flux) (a b : ℝ) :
    (Hblock f a (b/f.q)).charpoly = (P f).map (algebraMap ℝ ℂ)-
      Polynomial.C ((2*Real.cos a+2*Real.cos b:ℝ):ℂ) := by
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
  have hqb : (f.q:ℝ)*(b/f.q) = b := by field_simp
  rw [energy_chambers_polynomial,real_to_complex,hqb]
  congr 1
  rw [show phase a+(phase a)⁻¹+phase b+(phase b)⁻¹ =
    (phase a+(phase a)⁻¹)+(phase b+(phase b)⁻¹) by ring,phase_pair a,phase_pair b]
  push_cast
  ring

theorem block_green_chambers (f : Flux) (a b : ℝ) (z : ℂ)
    (hz : ¬ ∃ e ∈ fullSpectrum f, z = (e:ℂ)) :
    (∫ s : ℝ, (z-s)⁻¹ ∂blockLaw f (a,b/f.q)) =
      ((P f).derivative.eval₂ (algebraMap ℝ ℂ) z/(f.q:ℂ))*
        ((P f).eval₂ (algebraMap ℝ ℂ) z-(2*Real.cos a+2*Real.cos b:ℝ))⁻¹ := by
  rw [blockLaw,matrix_law_cauchy _ (Hblock_hermitian f a (b/f.q)) z
    (block_charpoly_off_spectrum f a (b/f.q) z hz),block_chambers_cosine]
  simp only [Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero,
    Polynomial.derivative_map,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_map]
  ring

/-- A.1 Step 3: average the normalized block-resolvent trace and apply
the logarithmic derivative of Chambers' determinant. The compact spectral
support justifies this at every energy off the spectrum. -/
theorem magnetic_green_composition (f : Flux) (z : ℂ)
    (hz : ¬ ∃ e ∈ fullSpectrum f, z = (e:ℂ)) :
    magneticGreen f z =
      ((P f).derivative.eval₂ (algebraMap ℝ ℂ) z/(f.q:ℂ))*
        freeGreen ((P f).eval₂ (algebraMap ℝ ℂ) z) := by
  rw [magneticGreen,magnetic_integral f _ (magnetic_cauchy_integrable f z hz)]
  simp_rw [block_green_chambers f _ _ z hz]
  rw [integral_const_mul,freeGreen,freeLaw,integral_map (by fun_prop) (by fun_prop)]

end HarperSquare.ProveSiteRes
