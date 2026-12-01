import HarperSquare.ProveSiteRes.FreeCounts
import HarperSquare.MeasureTools

/-! Proposition 4.2, proof paragraph 1: expand the actual free-square
two-angle integrand uniformly for |x|<1, integrate its Fourier monomials
(the existing `free_moments` balanced-return count), then use (2.3).
This does not use the general momentum mean or period-trace moments. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.TransferSteps
open ProveSiteRes

theorem joint_mass (x : ℝ) (hx : |x| < 1) :
    (2*Real.pi)⁻¹*(∫ k in (0:ℝ)..2*Real.pi,
      (2*Real.pi)⁻¹*(∫ a in (0:ℝ)..2*Real.pi,
        (1+x/2*(Real.cos k+Real.cos a))⁻¹)) = M x := by
  let S : ℝ × ℝ → ℝ := fun p => 2*Real.cos p.1+2*Real.cos p.2
  have hS (p : ℝ × ℝ) : |S p| ≤ 4 := by
    dsimp [S]
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos p.1,Real.cos_le_one p.1,
      Real.neg_one_le_cos p.2,Real.cos_le_one p.2]
  let v : ℝ × ℝ → ℝ := fun p => -x/4*S p
  have hv (p : ℝ × ℝ) : |v p| ≤ |x| := by
    dsimp [v]
    rw [abs_mul,abs_div,abs_neg]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (hS p) (abs_nonneg x)]
  have hd (p : ℝ × ℝ) : 0 < 1-v p := by linarith [(abs_le.mp (hv p)).2]
  let F : ℝ × ℝ → ℂ := fun p => ((1-v p)⁻¹:ℝ)
  have hF : Integrable F angleTorus := by
    refine (integrable_const ((1-|x|)⁻¹)).mono' (by dsimp [F,v,S]; fun_prop) ?_
    apply Eventually.of_forall
    intro p
    simp only [F,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hd p))]
    exact inv_anti₀ (by linarith) (by linarith [(abs_le.mp (hv p)).2])
  have hseries := hasSum_integral_of_dominated_convergence (μ := angleTorus)
    (F := fun d p => ((v p:ℂ)^d)) (f := F) (fun d _ => |x|^d)
    (fun d => (by dsimp [v,S]; fun_prop : Continuous (fun p => (v p:ℂ)^d)).aestronglyMeasurable)
    (fun d => Eventually.of_forall fun p => by
      simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv p) d)
    (Eventually.of_forall fun _ => summable_geometric_of_lt_one (abs_nonneg x) hx)
    (integrable_const _)
    (Eventually.of_forall fun p => by
      simpa only [F,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,one_div]
        using hasSum_geometric_of_norm_lt_one
          (show ‖(v p:ℂ)‖<1 by simpa using (hv p).trans_lt hx))
  have hmom (d : ℕ) : (∫ p, (v p:ℂ)^d ∂angleTorus) =
      (returnCount d:ℂ)*(x/4:ℂ)^d := by
    have hfree := free_moments d
    rw [freeLaw,integral_map (by fun_prop) (by fun_prop)] at hfree
    have he (p : ℝ × ℝ) : (v p:ℂ)^d = (-x/4:ℂ)^d*(S p:ℂ)^d := by
      simp only [v,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
        Complex.ofReal_ofNat,mul_pow]
    simp_rw [he]
    rw [integral_const_mul,hfree]
    by_cases hd : Even d
    · rw [show (-x/4:ℂ)= -(x/4:ℂ) by ring,hd.neg_pow]
      ring
    · simp [returnCount,hd]
  simp_rw [hmom] at hseries
  have href := Complex.hasSum_ofReal.mpr (reference_returns x (abs_lt.mp hx))
  have hmass : (∫ p, F p ∂angleTorus) = (M x:ℂ) := by
    apply hseries.unique
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using href
  change (∫ p : ℝ × ℝ, F p ∂angleLaw.prod angleLaw) = _ at hmass
  rw [integral_prod F hF] at hmass
  simp_rw [angle_integral] at hmass
  have he (k a : ℝ) : F (k,a) = ((1+x/2*(Real.cos k+Real.cos a))⁻¹:ℝ) := by
    dsimp [F,v,S]
    congr 2
    ring
  simp_rw [he,intervalIntegral.integral_ofReal] at hmass
  have hcast (r : ℝ) : (2*Real.pi:ℂ)⁻¹*(r:ℂ)=((2*Real.pi)⁻¹*r:ℝ) := by push_cast; rfl
  simp_rw [hcast,intervalIntegral.integral_ofReal] at hmass
  exact_mod_cast hmass

end HarperSquare.TransferSteps
