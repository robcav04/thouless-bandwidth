import HarperSquare.Interfaces
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.RCLike.Sqrt

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Complex
namespace HarperSquare.ProveSiteRes

/-- A.1 Step 2 and A.2 Step 2: the one-angle integral has one contributing
pole. This is the compactified upper-half-plane contour after the tangent
half-angle substitution: its two poles map to reciprocal points, one inside
and one outside the unit circle. -/
theorem cosine_resolvent_from_root (c : ℝ) (hc : c ≠ 0) (r : ℂ)
    (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    (2*Real.pi:ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi,
      ((c:ℂ)*(r+r⁻¹)-(2*c*Real.cos θ:ℝ))⁻¹) =
      ((c:ℂ)*(r⁻¹-r))⁻¹ := by
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have hrnorm : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hout : 1 < ‖r⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hrnorm).mpr hr
  have hD : r⁻¹-r ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    linarith
  have hfar (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : z-r⁻¹ ≠ 0 := by
    intro he
    have hn : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [sub_eq_zero.mp he] at hn
    linarith
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z-r⁻¹)⁻¹) (Metric.closedBall 0 1) := by
    intro z hz
    exact (((hasDerivAt_id z).sub_const r⁻¹).inv (hfar z hz)).differentiableAt.differentiableWithinAt
  have hint := hd.circleIntegral_sub_inv_smul
    (w := r) (by simpa only [Metric.mem_ball,dist_zero_right] using hr)
  have hcircle (θ : ℝ) : circleMap 0 1 θ = phase θ := by simp [circleMap,phase]
  have hint' : (∫ θ in (0:ℝ)..2*Real.pi,
      (phase θ*Complex.I)*((phase θ-r)⁻¹*(phase θ-r⁻¹)⁻¹)) =
      (2*Real.pi*Complex.I:ℂ)*(r-r⁻¹)⁻¹ := by
    simpa only [circleIntegral,deriv_circleMap,hcircle,smul_eq_mul] using hint
  have hpoint (θ : ℝ) :
      (phase θ*Complex.I)*((phase θ-r)⁻¹*(phase θ-r⁻¹)⁻¹) =
      (-Complex.I*(c:ℂ))*((c:ℂ)*(r+r⁻¹)-(2*c*Real.cos θ:ℝ))⁻¹ := by
    have hn : ‖phase θ‖ = 1 := by simp [phase,Complex.norm_exp]
    have hz0 : phase θ ≠ 0 := by intro hz; rw [hz,norm_zero] at hn; norm_num at hn
    have hzr : phase θ-r ≠ 0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [hn] at he
      linarith
    have hzw : phase θ-r⁻¹ ≠ 0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [hn] at he
      linarith
    have hphase := phase_pair θ
    have hfac : (c:ℂ)*(r+r⁻¹)-(2*c*Real.cos θ:ℝ) =
        -(c:ℂ)*(phase θ)⁻¹*(phase θ-r)*(phase θ-r⁻¹) := by
      have hh : (2*c*Real.cos θ:ℝ) = c*(2*Real.cos θ) := by ring
      rw [hh]
      simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
      rw [← hphase]
      field_simp [hr0,hz0]
      ring
    rw [hfac]
    field_simp [hcC,hz0,hzr,hzw] <;> ring
  have he : (∫ θ in (0:ℝ)..2*Real.pi,
      (phase θ*Complex.I)*((phase θ-r)⁻¹*(phase θ-r⁻¹)⁻¹)) =
      (-Complex.I*(c:ℂ))*(∫ θ in (0:ℝ)..2*Real.pi,
        ((c:ℂ)*(r+r⁻¹)-(2*c*Real.cos θ:ℝ))⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun θ _ => hpoint θ)
  rw [he,show r-r⁻¹ = -(r⁻¹-r) by ring,inv_neg] at hint'
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize hJ : (∫ θ in (0:ℝ)..2*Real.pi,
    ((c:ℂ)*(r+r⁻¹)-(2*c*Real.cos θ:ℝ))⁻¹) = J at hint' ⊢
  have hcJ : (c:ℂ)*J = (2*Real.pi:ℂ)*(r⁻¹-r)⁻¹ := by
    calc
      (c:ℂ)*J = (Complex.I*(-Complex.I))*(c:ℂ)*J := by simp
      _ = Complex.I*((-Complex.I*(c:ℂ))*J) := by ring
      _ = Complex.I*((2*Real.pi*Complex.I:ℂ)*(-(r⁻¹-r)⁻¹)) := congrArg (fun w : ℂ => Complex.I*w) hint'
      _ = -(2*Real.pi:ℂ)*(Complex.I*Complex.I)*(r⁻¹-r)⁻¹ := by ring
      _ = (2*Real.pi:ℂ)*(r⁻¹-r)⁻¹ := by rw [Complex.I_mul_I]; ring
  calc
    (2*Real.pi:ℂ)⁻¹*J = (2*Real.pi:ℂ)⁻¹*((c:ℂ)⁻¹*((c:ℂ)*J)) := by rw [inv_mul_cancel_left₀ hcC]
    _ = (2*Real.pi:ℂ)⁻¹*((c:ℂ)⁻¹*((2*Real.pi:ℂ)*(r⁻¹-r)⁻¹)) := by rw [hcJ]
    _ = ((2*Real.pi:ℂ)⁻¹*(2*Real.pi:ℂ))*(c:ℂ)⁻¹*(r⁻¹-r)⁻¹ := by ring
    _ = ((c:ℂ)*(r⁻¹-r))⁻¹ := by
      rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num) hpi),one_mul,mul_inv_rev]
      ring

theorem complex_sqrt_square (z : ℂ) : Complex.sqrt z^2 = z := by
  simpa only [Complex.sqrt,Nat.cast_ofNat] using Complex.cpow_nat_inv_pow z (n := 2) (by decide)

theorem upper_sqrt_quadrant (z : ℂ) (hz : 0 < z.im) :
    0 < (Complex.sqrt z).re ∧ 0 < (Complex.sqrt z).im := by
  have hn : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.mpr hz.ne'
  have hre : (Complex.sqrt z).re = Real.sqrt ((‖z‖+z.re)/2) := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
  have him : (Complex.sqrt z).im = Real.sqrt ((‖z‖-z.re)/2) := by
    rw [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt hz.le]
  rw [hre,him]
  exact ⟨Real.sqrt_pos.mpr (by linarith [neg_abs_le z.re]),
    Real.sqrt_pos.mpr (by linarith [le_abs_self z.re])⟩

/-- The Cayley image of the upper pole i sqrt(z-2c)/sqrt(z+2c)
is the inside root r=(sqrt(z+2c)-sqrt(z-2c))/(sqrt(z+2c)+sqrt(z-2c)).
Both square roots are principal roots in the first quadrant. -/
theorem upper_cosine_root (z : ℂ) (hz : 0 < z.im) (c : ℝ) (hc : c ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ‖r‖ < 1 ∧
      (c:ℂ)*(r+r⁻¹) = z ∧
      (c:ℂ)*(r⁻¹-r) = Complex.sqrt (z-(2*c:ℝ))*Complex.sqrt (z+(2*c:ℝ)) := by
  let a := Complex.sqrt (z-(2*c:ℝ))
  let b := Complex.sqrt (z+(2*c:ℝ))
  have ha := upper_sqrt_quadrant (z-(2*c:ℝ)) (by simpa using hz)
  have hb := upper_sqrt_quadrant (z+(2*c:ℝ)) (by simpa using hz)
  change 0 < a.re ∧ 0 < a.im at ha
  change 0 < b.re ∧ 0 < b.im at hb
  have ha2 : a^2 = z-(2*c:ℝ) := complex_sqrt_square _
  have hb2 : b^2 = z+(2*c:ℝ) := complex_sqrt_square _
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  have hquad : b^2-a^2 = 4*(c:ℂ) := by rw [ha2,hb2]; push_cast; ring
  have hquad' : b^2+a^2 = 2*z := by rw [ha2,hb2]; push_cast; ring
  have hquad0 : b^2-a^2 ≠ 0 := by rw [hquad]; exact mul_ne_zero (by norm_num) hcC
  have hsum : b+a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.zero_re] at hr
    linarith [ha.1,hb.1]
  have hdiff : b-a ≠ 0 := by
    intro h
    have he := congrArg (fun w : ℂ => w^2) (sub_eq_zero.mp h)
    rw [hb2,ha2] at he
    have hc0 : (4:ℂ)*(c:ℂ) = 0 := by push_cast at he; linear_combination he
    exact hcC ((mul_eq_zero.mp hc0).resolve_left (by norm_num))
  have hnorm : ‖b-a‖ < ‖b+a‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
    nlinarith [mul_pos ha.1 hb.1,mul_pos ha.2 hb.2]
  let r := (b-a)/(b+a)
  have hr0 : r ≠ 0 := div_ne_zero hdiff hsum
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hsum)]
    exact hnorm
  refine ⟨r,hr0,hr,?_,?_⟩
  · calc
      (c:ℂ)*(r+r⁻¹) = (c:ℂ)*(2*(b^2+a^2)/(b^2-a^2)) := by
        dsimp [r]
        field_simp [hsum,hdiff,hquad0]
        ring
      _ = z := by rw [hquad,hquad']; field_simp [hcC] <;> ring
  · calc
      (c:ℂ)*(r⁻¹-r) = (c:ℂ)*(4*a*b/(b^2-a^2)) := by
        dsimp [r]
        field_simp [hsum,hdiff,hquad0]
        ring
      _ = a*b := by rw [hquad]; field_simp [hcC] <;> ring

/-- A.1 Step 2 and A.2 Step 2, the east-angle integration. The PRODUCT
of principal square roots records the upper-half-plane branch. -/
theorem one_angle_green (z : ℂ) (hz : 0 < z.im) (c : ℝ) :
    (2*Real.pi:ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, (z-(2*c*Real.cos θ:ℝ))⁻¹) =
      (Complex.sqrt (z-(2*c:ℝ))*Complex.sqrt (z+(2*c:ℝ)))⁻¹ := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero,zero_mul,Complex.ofReal_zero,sub_zero,add_zero,
      intervalIntegral.integral_const,sub_zero,Complex.real_smul]
    rw [← pow_two,complex_sqrt_square]
    have hpi : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    push_cast
    field_simp
  · obtain ⟨r,hr0,hr,ht,hD⟩ := upper_cosine_root z hz c hc
    have h := cosine_resolvent_from_root c hc r hr0 hr
    rw [ht,hD] at h
    exact h

end HarperSquare.ProveSiteRes

