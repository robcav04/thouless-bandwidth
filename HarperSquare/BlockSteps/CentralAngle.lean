import HarperSquare.ProveSite.CentralPath
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Lemma 2.2, final sentence. Factor the quadratic energy zero, take its
positive square root and invert that local coordinate. The corresponding
angle coordinate is sqrt(2) sin(theta/2), whose square is 1-cos(theta). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.BlockSteps

theorem central_quadratic_factor (f : Flux) (hq : Even f.q) :
    ∃ A : ℝ[X],
      (∀ E : ℝ, 1-chi f*(P f).eval E/4 = E^2*A.eval E) ∧
      A.eval 0 = -chi f*(P f).derivative.derivative.eval 0/8 ∧ 0 < A.eval 0 := by
  let Q : ℝ[X] := 1-C (chi f/4)*P f
  have hd : X^2 ∣ Q := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    interval_cases d
    · rw [coeff_zero_eq_eval_zero]
      simp only [Q,eval_sub,eval_one,eval_mul,eval_C,FoldProofs.central_value f hq]
      nlinarith [ProveSite.chi_square f hq]
    · have hh := ProveSite.path_even_first f hq
      simp only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.zero_add,
        Nat.cast_zero,zero_add,mul_one] at hh
      simp [Q,Polynomial.coeff_one,hh]
  obtain ⟨A,hA⟩ := hd
  have he (E : ℝ) : 1-chi f*(P f).eval E/4 = E^2*A.eval E := by
    have hh := congrArg (fun p : ℝ[X] => p.eval E) hA
    simpa [Q,div_mul_eq_mul_div] using hh
  have hc := congrArg (fun p : ℝ[X] => p.coeff 2) hA
  have h2 : (P f).derivative.derivative.eval 0 = 2*(P f).coeff 2 := by
    simp [← coeff_zero_eq_eval_zero,coeff_derivative]
    ring
  have hval : A.eval 0 = -chi f*(P f).derivative.derivative.eval 0/8 := by
    simp [Q,Polynomial.coeff_one,coeff_X_pow_mul',coeff_zero_eq_eval_zero] at hc
    linear_combination -hc + chi f/8*h2
  refine ⟨A,he,hval,?_⟩
  rw [hval]
  have hn := ProveSite.central_second_neg f hq
  linarith

/-- Signed angle measured from the touching tip: the level is
4 chi cos(theta). The two energy branches have opposite nonzero slopes. -/
theorem central_angle_branches (f : Flux) (hq : Even f.q) :
    ∃ (ep em : ℝ → ℝ) (s : ℝ), 0 < s ∧ ep 0 = 0 ∧ em 0 = 0 ∧
      HasDerivAt ep s 0 ∧ HasDerivAt em (-s) 0 ∧
      ∀ᶠ θ in 𝓝 (0:ℝ),
        (P f).eval (ep θ) = 4*chi f*Real.cos θ ∧
        (P f).eval (em θ) = 4*chi f*Real.cos θ := by
  obtain ⟨A,hA,hA0,hpos⟩ := central_quadratic_factor f hq
  let r : ℝ → ℝ := fun E => E*Real.sqrt (A.eval E)
  have hr0 : r 0 = 0 := by simp [r]
  have hsqrt : Real.sqrt (A.eval 0) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hAa : AnalyticAt ℝ A.eval 0 := analyticAt_id.aeval_polynomial A
  have hdr : HasStrictDerivAt r (Real.sqrt (A.eval 0)) 0 := by
    convert! (hasStrictDerivAt_id (0:ℝ)).mul
      ((Real.hasStrictDerivAt_sqrt hpos.ne').comp 0 hAa.hasStrictDerivAt) using 1
      <;> first | rfl | simp [r]
  let inv := hdr.localInverse r _ _ hsqrt
  have hi0 : inv 0 = 0 := by
    have hh := (hdr.eventually_left_inverse hsqrt).self_of_nhds
    simpa only [hr0] using hh
  have hi : HasDerivAt inv (Real.sqrt (A.eval 0))⁻¹ 0 := by
    have hh := (hdr.to_localInverse hsqrt).hasDerivAt
    simpa only [hr0] using hh
  have hright : ∀ᶠ y in 𝓝 (0:ℝ), r (inv y) = y := by
    simpa only [hr0] using hdr.eventually_right_inverse hsqrt
  let a : ℝ → ℝ := fun θ => Real.sqrt 2*Real.sin (θ/2)
  have ha0 : a 0 = 0 := by simp [a]
  have hda : HasDerivAt a (Real.sqrt 2/2) 0 := by
    simpa [a,div_eq_mul_inv] using
      (((hasDerivAt_id (0:ℝ)).div_const 2).sin.const_mul (Real.sqrt 2))
  let ep : ℝ → ℝ := fun θ => inv (a θ)
  let em : ℝ → ℝ := fun θ => inv (-a θ)
  let s := Real.sqrt 2/2*(Real.sqrt (A.eval 0))⁻¹
  have hdep : HasDerivAt ep s 0 := by
    have hip : HasDerivAt inv (Real.sqrt (A.eval 0))⁻¹ (a 0) := by rw [ha0]; exact hi
    simpa only [ep,s,Function.comp_def,mul_comm] using hip.comp 0 hda
  have hdem : HasDerivAt em (-s) 0 := by
    have him : HasDerivAt inv (Real.sqrt (A.eval 0))⁻¹ (-a 0) := by rw [ha0,neg_zero]; exact hi
    simpa only [em,s,Function.comp_def,Pi.neg_apply,mul_neg,neg_mul,mul_comm] using him.comp 0 hda.neg
  have hcontp : Tendsto ep (𝓝 0) (𝓝 0) := by
    simpa [ep,ha0,hi0] using hdep.continuousAt.tendsto
  have hcontm : Tendsto em (𝓝 0) (𝓝 0) := by
    simpa [em,ha0,hi0] using hdem.continuousAt.tendsto
  have hAnear : ∀ᶠ E in 𝓝 (0:ℝ), 0 ≤ A.eval E := by
    have hh := A.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)
    exact hh.mono (fun E hE => hE.le)
  have hAp : ∀ᶠ θ in 𝓝 (0:ℝ), 0 ≤ A.eval (ep θ) := hcontp.eventually hAnear
  have hAm : ∀ᶠ θ in 𝓝 (0:ℝ), 0 ≤ A.eval (em θ) := hcontm.eventually hAnear
  have hrp : ∀ᶠ θ in 𝓝 (0:ℝ), r (ep θ) = a θ :=
    hda.continuousAt.tendsto.eventually (by simpa [ha0] using hright)
  have hrm : ∀ᶠ θ in 𝓝 (0:ℝ), r (em θ) = -a θ :=
    hda.neg.continuousAt.tendsto.eventually (by simpa [ha0] using hright)
  refine ⟨ep,em,s,mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
    (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),by simp [ep,ha0,hi0],
    by simp [em,ha0,hi0],hdep,hdem,?_⟩
  filter_upwards [hAp,hAm,hrp,hrm] with θ hAp hAm hrp hrm
  have hcos : (a θ)^2 = 1-Real.cos θ := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hh := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring] at hh
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have henergy (E y : ℝ) (hE : 0 ≤ A.eval E) (hr : r E = y)
      (hy : y^2 = 1-Real.cos θ) : (P f).eval E = 4*chi f*Real.cos θ := by
    have hh := congrArg (fun z : ℝ => z^2) hr
    simp only [r,mul_pow,Real.sq_sqrt hE] at hh
    have hlevel := hA E
    have hchi := ProveSite.chi_square f hq
    have hfactor : (chi f-1)*(chi f+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with htip | htip
    · have hc : chi f = 1 := by linarith
      rw [hc] at hlevel ⊢
      nlinarith
    · have hc : chi f = -1 := by linarith
      rw [hc] at hlevel ⊢
      nlinarith
  exact ⟨henergy _ _ hAp hrp hcos,
    henergy _ _ hAm hrm (by simpa only [neg_sq] using hcos)⟩

end HarperSquare.BlockSteps
