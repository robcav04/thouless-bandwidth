import HarperSquare.ProveExamples.Elementary

noncomputable section
open scoped Topology ComplexConjugate
open Filter Set
namespace HarperSquare.ProveExamples

/-- The angular differential used in Example 7.4. -/
theorem angle_differential (z v : ℂ) (hz : ‖z‖=1) :
    (v/(Complex.I*z)).re=z.re*v.im-z.im*v.re := by
  rw [div_eq_mul_inv,mul_inv_rev,Complex.inv_eq_conj hz,Complex.inv_I]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- The continued half-flux quartic on a unit z, as used in Example 7.4. -/
theorem half_trace_unit (a : ℝ) (ha : 0<a) (z : ℂ) (hz : ‖z‖=1) :
    D halfFlux (Complex.I*a) z =
      (4*(1-a^2+(a⁻¹-a)^2*z.im^2):ℝ) := by
  have hn : z.re^2+z.im^2=1 := by
    have hh := Complex.normSq_eq_norm_sq z
    rw [hz] at hh
    simpa [Complex.normSq, pow_two] using hh
  have hzz : z^2+z⁻¹^2 = (2-4*z.im^2:ℝ) := by
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
  rw [prop5a_cleared_trace,hzz]
  unfold r
  simp only [mul_inv_rev,Complex.inv_I,Complex.ofReal_inv]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  ring_nf
  simp only [Complex.I_sq]
  ring

end HarperSquare.ProveExamples
