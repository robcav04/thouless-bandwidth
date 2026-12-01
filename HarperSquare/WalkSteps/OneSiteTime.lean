import HarperSquare.PreprintSquareCurve
import HarperSquare.ProveExamples.OneSite
import HarperSquare.ProveWalk.AnalyticDualTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Example 3.3: the swapped circle in the two resolved quartic
charts. Its angular tangent is v_x(alpha)^(-1) times the Hamiltonian
velocity, so the dual elapsed-time differential is d alpha / v_x(alpha). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter
namespace HarperSquare.WalkSteps

def swappedPatch (x α : ℝ) : ℂ × ℂ :=
  ((Real.tan (α/2):ℝ), ((1+Real.tan (α/2)^2)*delta x α:ℝ))

lemma delta_derivative (x α : ℝ) (hx : |x|<1) :
    HasDerivAt (delta x) (-x^2*Real.sin α*Real.cos α/delta x α) α := by
  have hp := ExampleProofs.delta_positive x hx α
  have hd := ((hasDerivAt_const α 1).sub ((Real.hasDerivAt_sin α).pow 2 |>.const_mul (x^2))).sqrt
    (Real.sqrt_pos.mp hp).ne'
  convert hd using 1
  · rfl
  · dsimp [delta]
    field_simp [hp.ne']
    <;> ring

lemma tangent_half_data (α : ℝ) (hc : Real.cos (α/2)≠0) :
    Real.sin α*(1+Real.tan (α/2)^2)=2*Real.tan (α/2) ∧
    Real.tan (α/2)*Real.sin α+Real.cos α=1 ∧
    (Real.cos (α/2)^2)⁻¹=1+Real.tan (α/2)^2 := by
  have hs := Real.sin_sq_add_cos_sq (α/2)
  have hd : Real.sin α=2*Real.sin (α/2)*Real.cos (α/2) := by
    simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
  have hcd : Real.cos α=Real.cos (α/2)^2-Real.sin (α/2)^2 := by
    simpa only [show 2*(α/2)=α by ring] using Real.cos_two_mul' (α/2)
  rw [Real.tan_eq_sin_div_cos]
  refine ⟨?_,?_,?_⟩
  · rw [hd]
    field_simp [hc]
    linear_combination Real.sin (α/2)*hs
  · rw [hd,hcd]
    field_simp [hc]
    nlinarith [hs]
  · field_simp [hc]
    nlinarith [hs]

lemma swapped_patch_level (x α : ℝ) (hx : |x|<1) (hc : Real.cos (α/2)≠0) :
    (swappedPatch x α).2^2 = Preprint.squareQuartic x (swappedPatch x α).1 := by
  have hs := (tangent_half_data α hc).1
  have hd : delta x α^2=1-x^2*Real.sin α^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ExampleProofs.delta_positive x hx α)).le
  have he : ((1+Real.tan (α/2)^2)*delta x α)^2 =
      (1+Real.tan (α/2)^2)^2-4*x^2*Real.tan (α/2)^2 := by
    linear_combination (1+Real.tan (α/2)^2)^2*hd -
      x^2*(Real.sin α*(1+Real.tan (α/2)^2)+2*Real.tan (α/2))*hs
  simpa only [swappedPatch, Preprint.squareQuartic, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal he

lemma swapped_patch_derivative (x α : ℝ) (hx : |x|<1) (hc : Real.cos (α/2)≠0) :
    HasDerivAt (swappedPatch x)
      ((delta x α:ℂ)⁻¹ • Preprint.squareVelocity x true (swappedPatch x α)) α := by
  obtain ⟨hs,hi,hcos⟩ := tangent_half_data α hc
  have hp := ExampleProofs.delta_positive x hx α
  have hd : delta x α^2=1-x^2*Real.sin α^2 := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have hz : HasDerivAt (fun α : ℝ => Real.tan (α/2)) ((1+Real.tan (α/2)^2)/2) α := by
    convert (Real.hasDerivAt_tan hc).comp α ((hasDerivAt_id α).div_const 2) using 1
    · rfl
    · rw [one_div,hcos]
      ring
  have hR := ((hz.pow 2).const_add 1).mul (delta_derivative x α hx)
  have he : ((2*Real.tan (α/2)*((1+Real.tan (α/2)^2)/2))*delta x α+
      (1+Real.tan (α/2)^2)*(-x^2*Real.sin α*Real.cos α/delta x α)) =
      (Real.tan (α/2)*(1+Real.tan (α/2)^2)-2*x^2*Real.tan (α/2))/delta x α := by
    field_simp [hp.ne']
    linear_combination Real.tan (α/2)*(1+Real.tan (α/2)^2)*hd -
      x^2*(Real.tan (α/2)*Real.sin α+Real.cos α)*hs - 2*x^2*Real.tan (α/2)*hi
  have hR' : HasDerivAt (fun α : ℝ => (1+Real.tan (α/2)^2)*delta x α)
      ((Real.tan (α/2)*(1+Real.tan (α/2)^2)-2*x^2*Real.tan (α/2))/delta x α) α := by
    convert hR using 1
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply] using he.symm
  convert hz.ofReal_comp.prodMk hR'.ofReal_comp using 1
  · rfl
  · apply Prod.ext
    · dsimp [swappedPatch,Preprint.squareVelocity]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
      <;> ring
    · dsimp [swappedPatch,Preprint.squareVelocity]
      push_cast
      ring

/-- Example 3.3: a dual Hamiltonian time form evaluates the explicit
swapped-circle tangent as dα/v_x(α), in the regular quartic chart. -/
lemma swapped_time_form (x α : ℝ) (hx : |x|<1) (hc : Real.cos (α/2)≠0)
    (η : (ℂ × ℂ) →L[ℂ] ℂ)
    (hη : η (Preprint.squareVelocity x true (swappedPatch x α))=1) :
    η (deriv (swappedPatch x) α) = (delta x α:ℂ)⁻¹ := by
  rw [(swapped_patch_derivative x α hx hc).deriv, map_smul, hη, smul_eq_mul, mul_one]

lemma swapped_patch_recover (x α : ℝ) (hc : Real.cos (α/2)≠0) :
    (2*(x:ℂ)*(swappedPatch x α).1+Complex.I*(swappedPatch x α).2)/
      (1+(swappedPatch x α).1^2) = (x*Real.sin α:ℝ)+Complex.I*delta x α := by
  have hs := (tangent_half_data α hc).1
  have hn : (1+(Real.tan (α/2):ℂ)^2)≠0 := by
    exact_mod_cast (ne_of_gt (show (0:ℝ)<1+Real.tan (α/2)^2 by positivity))
  dsimp only [swappedPatch]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  field_simp [hn]
  have hsC : (Real.sin α:ℂ)*(1+(Real.tan (α/2):ℂ)^2)=2*(Real.tan (α/2):ℂ) := by
    exact_mod_cast hs
  linear_combination -(x:ℂ)*hsC

lemma swapped_reciprocal_derivative (x α : ℝ) (hx : |x|<1)
    (hc : Real.cos ((Real.pi-α)/2)≠0) :
    HasDerivAt (fun β => swappedPatch x (Real.pi-β))
      ((delta x α:ℂ)⁻¹ • Preprint.squareVelocity x false (swappedPatch x (Real.pi-α))) α := by
  have hsub : HasDerivAt (fun β : ℝ => Real.pi-β) (-1) α := by
    simpa only [id_eq] using (hasDerivAt_id α).const_sub Real.pi
  have hd := (swapped_patch_derivative x (Real.pi-α) hx hc).scomp α hsub
  have he : delta x (Real.pi-α)=delta x α := by simp [delta,Real.sin_pi_sub]
  have hscaled : (-1:ℝ) • ((delta x (Real.pi-α):ℂ)⁻¹ •
      Preprint.squareVelocity x true (swappedPatch x (Real.pi-α))) =
      (delta x α:ℂ)⁻¹ • Preprint.squareVelocity x false (swappedPatch x (Real.pi-α)) := by
    rw [he]
    ext <;> simp [Preprint.squareVelocity,Prod.smul_mk,Complex.real_smul,smul_eq_mul] <;> ring
  simpa only [Function.comp_def,hscaled] using hd

lemma swapped_hamiltonian_flow (x τ : ℝ) (hx : |x|<1)
    (hc : Real.cos (oneSiteAngle x τ/2)≠0) :
    HasDerivAt (fun v => swappedPatch x (oneSiteAngle x v))
      (Preprint.squareVelocity x true (swappedPatch x (oneSiteAngle x τ))) τ := by
  have hd := (swapped_patch_derivative x (oneSiteAngle x τ) hx hc).scomp τ
    ((ExampleProofs.inverse_elliptic_time x hx).2 τ)
  change HasDerivAt (fun v => swappedPatch x (oneSiteAngle x v))
    ((delta x (oneSiteAngle x τ):ℝ) • ((delta x (oneSiteAngle x τ):ℂ)⁻¹ •
      Preprint.squareVelocity x true (swappedPatch x (oneSiteAngle x τ)))) τ at hd
  have hscaled : (delta x (oneSiteAngle x τ):ℝ) •
      ((delta x (oneSiteAngle x τ):ℂ)⁻¹ •
        Preprint.squareVelocity x true (swappedPatch x (oneSiteAngle x τ))) =
      Preprint.squareVelocity x true (swappedPatch x (oneSiteAngle x τ)) := by
    rw [← smul_assoc]
    have hcoef : (delta x (oneSiteAngle x τ):ℝ) • (delta x (oneSiteAngle x τ):ℂ)⁻¹=(1:ℂ) := by
      rw [Complex.real_smul]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (ExampleProofs.delta_positive x hx (oneSiteAngle x τ)).ne')
    rw [hcoef,one_smul]
  simpa only [Function.comp_def,hscaled] using hd

lemma swapped_reciprocal_flow (x τ : ℝ) (hx : |x|<1)
    (hc : Real.cos ((Real.pi-oneSiteAngle x τ)/2)≠0) :
    HasDerivAt (fun v => swappedPatch x (Real.pi-oneSiteAngle x v))
      (Preprint.squareVelocity x false (swappedPatch x (Real.pi-oneSiteAngle x τ))) τ := by
  have hd := (swapped_reciprocal_derivative x (oneSiteAngle x τ) hx hc).scomp τ
    ((ExampleProofs.inverse_elliptic_time x hx).2 τ)
  change HasDerivAt (fun v => swappedPatch x (Real.pi-oneSiteAngle x v))
    ((delta x (oneSiteAngle x τ):ℝ) • ((delta x (oneSiteAngle x τ):ℂ)⁻¹ •
      Preprint.squareVelocity x false (swappedPatch x (Real.pi-oneSiteAngle x τ)))) τ at hd
  have hscaled : (delta x (oneSiteAngle x τ):ℝ) •
      ((delta x (oneSiteAngle x τ):ℂ)⁻¹ •
        Preprint.squareVelocity x false (swappedPatch x (Real.pi-oneSiteAngle x τ))) =
      Preprint.squareVelocity x false (swappedPatch x (Real.pi-oneSiteAngle x τ)) := by
    rw [← smul_assoc]
    have hcoef : (delta x (oneSiteAngle x τ):ℝ) • (delta x (oneSiteAngle x τ):ℂ)⁻¹=(1:ℂ) := by
      rw [Complex.real_smul]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (ExampleProofs.delta_positive x hx (oneSiteAngle x τ)).ne')
    rw [hcoef,one_smul]
  simpa only [Function.comp_def,hscaled] using hd

lemma swapped_charts_cover (α : ℝ) :
    Real.cos (α/2)≠0 ∨ Real.cos ((Real.pi-α)/2)≠0 := by
  have he : Real.cos ((Real.pi-α)/2)=Real.sin (α/2) := by
    rw [show (Real.pi-α)/2=Real.pi/2-α/2 by ring,Real.cos_sub]
    simp
  rw [he]
  by_cases hc : Real.cos (α/2)=0
  · right
    intro hs
    have ht := Real.sin_sq_add_cos_sq (α/2)
    simp [hc,hs] at ht
  · exact Or.inl hc

/-- The affine part of the swapped circle satisfies the actual Hamiltonian
equations (3.4), not merely a chosen angular density. The quartic chart
lemmas above supply the same time at z=0 and z=infinity. -/
lemma swapped_torus_hamiltonian (x α : ℝ) (hx : |x|<1) (hα : Real.sin α≠0) :
    HasDerivAt (fun β : ℝ => ((x*Real.sin β:ℝ)+Complex.I*delta x β,
      (Real.tan (β/2):ℂ)))
      ((delta x α:ℂ)⁻¹ • Preprint.flowVelocity ProveWalk.freeFlux
        ((x*Real.sin α:ℝ)+Complex.I*delta x α,(Real.tan (α/2):ℂ))) α := by
  let U : ℂ := (x*Real.sin α:ℝ)+Complex.I*delta x α
  let Z : ℂ := Real.tan (α/2)
  have hc : Real.cos (α/2)≠0 := by
    intro h
    apply hα
    rw [show α=2*(α/2) by ring,Real.sin_two_mul,h]
    ring
  have hs : Real.sin (α/2)≠0 := by
    intro h
    apply hα
    rw [show α=2*(α/2) by ring,Real.sin_two_mul,h]
    ring
  have hz : Z≠0 := Complex.ofReal_ne_zero.mpr (by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hs hc)
  have hd := ExampleProofs.delta_positive x hx α
  have hd2 : delta x α^2=1-(x*Real.sin α)^2 := by
    have hh := Real.sq_sqrt (Real.sqrt_pos.mp hd).le
    dsimp [delta] at hh ⊢
    nlinarith
  have hdata := ProveExamples.upper_circle_data (x*Real.sin α) (delta x α) hd hd2
  have hu : U≠0 := by
    intro he
    have hn : ‖U‖=1 := hdata.1
    simp [he] at hn
  have hsum : U+U⁻¹=(2*x*Real.sin α:ℝ) := by
    simpa only [hop,mul_assoc] using hdata.2.2.1
  have hdiff : U-U⁻¹=2*Complex.I*delta x α := by
    dsimp [U] at hsum ⊢
    push_cast at hsum ⊢
    linear_combination -hsum
  have hsq : U^2+1=(2*x*Real.sin α:ℝ)*U := by
    have hh := congrArg (fun z : ℂ => U*z) hsum
    rw [mul_add,mul_inv_cancel₀ hu] at hh
    simpa only [pow_two,mul_comm] using hh
  obtain ⟨hZsin,hZid,hZcos⟩ := tangent_half_data α hc
  have hZdiff : (Real.sin α:ℂ)*(Z-Z⁻¹)= -2*(Real.cos α:ℂ) := by
    have hsC : (Real.sin α:ℂ)*(1+Z^2)=2*Z := by dsimp only [Z]; exact_mod_cast hZsin
    have hiC : Z*(Real.sin α:ℂ)+(Real.cos α:ℂ)=1 := by dsimp only [Z]; exact_mod_cast hZid
    field_simp [hz]
    linear_combination 2*Z*hiC-hsC
  have hvel : Preprint.flowVelocity ProveWalk.freeFlux (U,Z)=
      (-Complex.I*(x:ℂ)*(Real.cos α:ℂ)*U,(delta x α:ℂ)*(1+Z^2)/2) := by
    rw [ProveWalk.freeAffineVelocity_eq (U,Z) ⟨hu,hz⟩]
    apply Prod.ext
    · dsimp only [ProveWalk.freeAffineVelocity]
      rw [hsq]
      simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
      calc
        _ = Complex.I/2*(x:ℂ)*U*((Real.sin α:ℂ)*(Z-Z⁻¹)) := by ring
        _ = _ := by rw [hZdiff]; ring
    · dsimp only [ProveWalk.freeAffineVelocity]
      rw [hdiff]
      linear_combination -(1+Z^2)*(delta x α:ℂ)/2*Complex.I_sq
  have hdu := ((Real.hasDerivAt_sin α).const_mul x).ofReal_comp.add
    ((delta_derivative x α hx).ofReal_comp.const_mul Complex.I)
  have hdz : HasDerivAt (fun β : ℝ => (Real.tan (β/2):ℂ)) ((1+Z^2)/2) α := by
    have hh := ((Real.hasDerivAt_tan hc).comp α ((hasDerivAt_id α).div_const 2)).ofReal_comp
    convert hh using 1
    · rfl
    · rw [one_div,hZcos]
      simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,
        Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
  rw [hvel]
  convert hdu.prodMk hdz using 1
  apply Prod.ext
  · dsimp only [Prod.smul_mk,smul_eq_mul,U]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
    linear_combination -(x:ℂ)*(Real.cos α:ℂ)*(delta x α:ℂ)*Complex.I_sq
  · dsimp only [Prod.smul_mk,smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']

lemma one_site_time_derivative (x α : ℝ) (hx : |x|<1) :
    HasDerivAt (oneSiteTime x) (delta x α)⁻¹ α := by
  have hc := elliptic_integrand_continuous x hx
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 α)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end HarperSquare.WalkSteps
