import HarperSquare.ProveEdges.CauchyCoarea
import HarperSquare.ProveEdges.UpperResponse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ProveEdges

lemma cauchy_poisson_real_part (u : ℝ) (z : ℂ) :
    (((Real.pi*Complex.I:ℂ)⁻¹)*((u:ℂ)-z)⁻¹).re =
      z.im/(Real.pi*((u-z.re)^2+z.im^2)) := by
  have hpi : (Real.pi*Complex.I:ℂ)⁻¹ = -((Real.pi:ℂ)⁻¹)*Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    simp [Complex.I_sq, mul_assoc]
    field_simp
    simp [Complex.I_sq]
  rw [hpi]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    div_eq_mul_inv, pow_two]
  <;> ring

/-- After coarea, this is the positive Poisson integral in Proposition
2.3, Step 1, written in its original energy coordinate. -/
lemma energy_cauchy_positive_real_part (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    0 < ((f.q:ℂ)/(Real.pi*Complex.I)*
      ∫ E : ℝ, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹).re := by
  let F : ℝ → ℂ := fun E => (f.q:ℂ)/(Real.pi*Complex.I)*
    ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹
  have hi : Integrable F := (energy_inverse_integrable f hq z hz).const_mul _
  have hne (E : ℝ) : ((((P f).eval E:ℝ):ℂ)-4*z) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith
  have hc : Continuous F := continuous_const.mul
    (((Complex.continuous_ofReal.comp (P f).continuous).sub continuous_const).inv₀ hne)
  have hpos (E : ℝ) : 0 < (F E).re := by
    have halg : F E = (((f.q:ℝ)/4:ℝ):ℂ)*((Real.pi*Complex.I:ℂ)⁻¹*
        ((((P f).eval E/4:ℝ):ℂ)-z)⁻¹) := by
      dsimp [F]
      push_cast
      field_simp
      <;> ring
    rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      cauchy_poisson_real_part]
    apply mul_pos (by positivity)
    apply div_pos hz
    exact mul_pos Real.pi_pos (by nlinarith [sq_pos_of_pos hz, sq_nonneg ((P f).eval E/4-z.re)])
  have hp := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp hc) hi.re (fun E => (hpos E).le) (hpos 0).ne'
  change 0 < ∫ E, (F E).re at hp
  have hRe : (∫ E, (F E).re) = (∫ E, F E).re := Complex.reCLM.integral_comp_comm hi
  rw [hRe] at hp
  dsimp [F] at hp
  rw [MeasureTheory.integral_const_mul] at hp
  exact hp

lemma upperEnergyResponse_positive (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    0 < (upperEnergyResponse f z).re := by
  have hi := energy_inverse_integrable f hq z hz
  have ht := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_mul
    ((f.q:ℂ)/(Real.pi*Complex.I))
  have he := tendsto_nhds_unique (upperEnergyResponse_limit f hq z hz) ht
  rw [he]
  exact energy_cauchy_positive_real_part f hq z hz

end HarperSquare.ProveEdges
