import HarperSquare.EdgeSteps.EnergyPrerequisites
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
open scoped Topology
open Set Metric Filter MeasureTheory Complex
namespace HarperSquare.ProveEdges

/-- Counterclockwise circular arc integral. The upper arc closes the
energy contour used in Proposition 2.3, Step 1. -/
def energyArc (F : ℂ → ℂ) (R a b : ℝ) : ℂ :=
  ∫ θ in a..b, (circleMap 0 R θ*Complex.I)*F (circleMap 0 R θ)

lemma energyArc_pole_integrable (z : ℂ) (R a b : ℝ) (hR : ‖z‖ < R) :
    IntervalIntegrable (fun θ => (circleMap 0 R θ*Complex.I)*(circleMap 0 R θ-z)⁻¹)
      volume a b := by
  have hz : z ∈ ball (0:ℂ) R := by simpa only [mem_ball_zero_iff] using hR
  exact (((continuous_circleMap 0 R).mul_const Complex.I).mul
    (continuous_circleMap_inv hz)).intervalIntegrable a b

lemma circle_endpoints (R : ℝ) :
    circleMap 0 R 0 = (R:ℂ) ∧ circleMap 0 R Real.pi = -(R:ℂ) ∧
      circleMap 0 R (2*Real.pi) = (R:ℂ) := by
  constructor
  · simp [circleMap]
  constructor
  · simp [circleMap, Complex.exp_pi_mul_I]
  · simp [circleMap, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

lemma real_pole_log_integral (z : ℂ) (hz : z.im ≠ 0) (R : ℝ) :
    (∫ E in (-R)..R, ((E:ℂ)-z)⁻¹) =
      Complex.log ((R:ℂ)-z)-Complex.log (-(R:ℂ)-z) := by
  have hslit (E : ℝ) : (E:ℂ)-z ∈ Complex.slitPlane := by
    right
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero] using hz
  have hd (E : ℝ) : HasDerivAt (fun t : ℝ => Complex.log ((t:ℂ)-z))
      (((E:ℂ)-z)⁻¹) E := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := E)).sub_const z).clog_real (hslit E)
  have hi : IntervalIntegrable (fun E : ℝ => ((E:ℂ)-z)⁻¹) volume (-R) R := by
    apply Continuous.intervalIntegrable
    apply Continuous.inv₀ (by fun_prop)
    intro E h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hh
    exact hz hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ => hd E) hi
  simpa only [Complex.ofReal_neg] using hh

/-- A pole above the real axis has a logarithmic primitive throughout
the lower half-disc. This identifies the lower arc with the real segment
before using the full-circle Cauchy integral. -/
lemma lower_arc_pole (z : ℂ) (hz : 0 < z.im) (R : ℝ) (hR : ‖z‖ < R) :
    energyArc (fun w => (w-z)⁻¹) R Real.pi (2*Real.pi) =
      Complex.log ((R:ℂ)-z)-Complex.log (-(R:ℂ)-z) := by
  have hRp : 0 < R := (norm_nonneg z).trans_lt hR
  have hslit (θ : ℝ) (hθ : θ ∈ Icc Real.pi (2*Real.pi)) :
      circleMap 0 R θ-z ∈ Complex.slitPlane := by
    right
    have hs : Real.sin θ ≤ 0 := by
      rw [← Real.sin_sub_two_pi θ]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [hθ.1, hθ.2]
    have hi : (circleMap 0 R θ-z).im < 0 := by
      rw [Complex.sub_im, circleMap_zero_im]
      nlinarith
    exact hi.ne
  have hd (θ : ℝ) (hθ : θ ∈ Icc Real.pi (2*Real.pi)) :
      HasDerivAt (fun t => Complex.log (circleMap 0 R t-z))
        ((circleMap 0 R θ*Complex.I)*(circleMap 0 R θ-z)⁻¹) θ := by
    simpa only [div_eq_mul_inv] using
      ((hasDerivAt_circleMap 0 R θ).sub_const z).clog_real (hslit θ hθ)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := Real.pi) (b := 2*Real.pi) (fun θ hθ => hd θ (by
      simpa only [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2*Real.pi)] using hθ))
    (energyArc_pole_integrable z R Real.pi (2*Real.pi) hR)
  simpa only [energyArc, (circle_endpoints R).2.1, (circle_endpoints R).2.2] using hh

lemma upper_arc_pole_below (z : ℂ) (hz : z.im < 0) (R : ℝ) (hR : ‖z‖ < R) :
    energyArc (fun w => (w-z)⁻¹) R 0 Real.pi =
      Complex.log (-(R:ℂ)-z)-Complex.log ((R:ℂ)-z) := by
  have hRp : 0 < R := (norm_nonneg z).trans_lt hR
  have hslit (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
      circleMap 0 R θ-z ∈ Complex.slitPlane := by
    right
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hi : 0 < (circleMap 0 R θ-z).im := by
      rw [Complex.sub_im, circleMap_zero_im]
      nlinarith
    exact hi.ne'
  have hd (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
      HasDerivAt (fun t => Complex.log (circleMap 0 R t-z))
        ((circleMap 0 R θ*Complex.I)*(circleMap 0 R θ-z)⁻¹) θ := by
    simpa only [div_eq_mul_inv] using
      ((hasDerivAt_circleMap 0 R θ).sub_const z).clog_real (hslit θ hθ)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := Real.pi) (fun θ hθ => hd θ (by
      simpa only [uIcc_of_le Real.pi_pos.le] using hθ))
    (energyArc_pole_integrable z R 0 Real.pi hR)
  simpa only [energyArc, (circle_endpoints R).1, (circle_endpoints R).2.1] using hh

/-- The elementary residue computation on the closed upper energy
contour. It is applied termwise to the simple partial fractions in 2.3. -/
lemma upper_contour_simple_pole (z : ℂ) (hz : z.im ≠ 0) (R : ℝ) (hR : ‖z‖ < R) :
    (∫ E in (-R)..R, ((E:ℂ)-z)⁻¹)+energyArc (fun w => (w-z)⁻¹) R 0 Real.pi =
      if 0 < z.im then 2*Real.pi*Complex.I else 0 := by
  by_cases hp : 0 < z.im
  · rw [if_pos hp, real_pole_log_integral z hz R,
      ← lower_arc_pole z hp R hR, add_comm]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (energyArc_pole_integrable z R 0 Real.pi hR)
      (energyArc_pole_integrable z R Real.pi (2*Real.pi) hR)
    change energyArc (fun w => (w-z)⁻¹) R 0 Real.pi+
      energyArc (fun w => (w-z)⁻¹) R Real.pi (2*Real.pi) = _
    rw [show energyArc (fun w => (w-z)⁻¹) R 0 Real.pi+
        energyArc (fun w => (w-z)⁻¹) R Real.pi (2*Real.pi) =
        circleIntegral (fun w => (w-z)⁻¹) 0 R from by
      simpa only [energyArc, circleIntegral, deriv_circleMap, smul_eq_mul] using hsplit]
    exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa only [mem_ball_zero_iff] using hR)
  · rw [if_neg hp, real_pole_log_integral z hz R,
      upper_arc_pole_below z (lt_of_le_of_ne (le_of_not_gt hp) hz) R hR]
    ring

end HarperSquare.ProveEdges
