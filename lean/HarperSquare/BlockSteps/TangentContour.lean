import HarperSquare.ProveSiteRes.AngleResidue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Appendix A.2, Step 2: transport the real tangent contour and its
residue to the circle by the Cayley map. No angular resolvent evaluation
is used in this calculation. -/
noncomputable section
open scoped Topology ComplexConjugate
open MeasureTheory Filter Set Complex
namespace HarperSquare.BlockSteps

/-- Algebraic identification of the Cayley image of the printed pole
with the root appearing in the circle residue. -/
theorem tangent_cayley_root_identity (z r : ℂ)
    (ht : r+r⁻¹ = z)
    (hD : r⁻¹-r = Complex.sqrt (z-2)*Complex.sqrt (z+2))
    (hz : 0 < z.im) :
    r = (Complex.sqrt (z+2)-Complex.sqrt (z-2))/
      (Complex.sqrt (z+2)+Complex.sqrt (z-2)) := by
  let a := Complex.sqrt (z-2)
  let b := Complex.sqrt (z+2)
  have ha := ProveSiteRes.upper_sqrt_quadrant (z-2) (by simpa using hz)
  have hb := ProveSiteRes.upper_sqrt_quadrant (z+2) (by simpa using hz)
  have hsum : b+a ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.zero_re] at hh
    linarith [ha.1,hb.1]
  have ha2 : a^2 = z-2 := ProveSiteRes.complex_sqrt_square _
  have hb2 : b^2 = z+2 := ProveSiteRes.complex_sqrt_square _
  have hquad : b^2-a^2 = 4 := by rw [ha2,hb2]; ring
  have hquad' : b^2+a^2 = 2*z := by rw [ha2,hb2]; ring
  have hr : r = (z-a*b)/2 := by
    change r⁻¹-r = a*b at hD
    linear_combination (1/2:ℂ)*ht - (1/2:ℂ)*hD
  change r = (b-a)/(b+a)
  rw [hr]
  apply (eq_div_iff hsum).mpr
  linear_combination -(b+a)/4*hquad' + (b-a)/4*hquad

theorem cayley_contour_substitution (F : ℝ → ℂ)
    (hp : Function.Periodic F (2*Real.pi)) :
    (∫ θ in (0:ℝ)..2*Real.pi, F θ) =
      ∫ v : ℝ, (2/(1+v^2):ℝ) • F (2*Real.arctan v) := by
  let f : ℝ → ℝ := fun v => 2*Real.arctan v
  have hd (v : ℝ) : HasDerivAt f (2/(1+v^2)) v := by
    convert (Real.hasDerivAt_arctan v).const_mul 2 using 1 <;> ring
  have hm : Set.InjOn f univ := by
    intro a _ b _ he
    apply Real.arctan_injective
    dsimp [f] at he
    linarith
  have him : f '' univ = Ioo (-Real.pi) Real.pi := by
    ext θ
    constructor
    · rintro ⟨v,_,rfl⟩
      dsimp [f]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan v,Real.arctan_lt_pi_div_two v]
    · intro hθ
      refine ⟨Real.tan (θ/2),mem_univ _,?_⟩
      dsimp [f]
      rw [Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]
      ring
  have hj := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f := f) (f' := fun v : ℝ => 2/(1+v^2))
    (fun v _ => (hd v).hasDerivWithinAt) hm F
  rw [him,setIntegral_univ] at hj
  have habs (v : ℝ) : |2/(1+v^2)| = 2/(1+v^2) := abs_of_pos (by positivity)
  simp_rw [habs] at hj
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add,show -Real.pi+2*Real.pi = Real.pi by ring] at hshift
  rw [← hshift,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  exact hj

/-- The upper pole maps inside the circle; its reflected lower pole
maps outside. This is the contour orientation used in A.2. -/
theorem cayley_upper_inside (p : ℂ) (hp : 0 < p.im) :
    ‖(1+I*p)/(1-I*p)‖ < 1 := by
  have hden : 1-I*p ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [Complex.mul_re] at hh
    linarith
  rw [norm_div,div_lt_one (norm_pos_iff.mpr hden)]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [normSq_apply,add_re,sub_re,one_re,mul_re,I_re,I_im,
    add_im,sub_im,one_im,mul_im,zero_mul,one_mul,zero_sub,zero_add]
  nlinarith

/-- A.2's rational real-line integral, evaluated from the Cauchy residue
of its Cayley image r. Its Jacobian is transported explicitly below. -/
theorem tangent_residue_via_cayley (z : ℂ) (hz : 0 < z.im)
    (p r : ℂ) (hp : 0 < p.im) (hpr : r = (1+I*p)/(1-I*p))
    (hr0 : r ≠ 0) (ht : r+r⁻¹ = z) :
    (Real.pi:ℂ)⁻¹ * (∫ v : ℝ, ((z-2)+(z+2)*(v:ℂ)^2)⁻¹) =
      (r⁻¹-r)⁻¹ := by
  have hr : ‖r‖ < 1 := by rw [hpr]; exact cayley_upper_inside p hp
  have hout : 1 < ‖r⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hr0)).mpr hr
  have hfar (w : ℂ) (hw : w ∈ Metric.closedBall 0 1) : w-r⁻¹ ≠ 0 := by
    intro he
    have hn : ‖w‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    rw [sub_eq_zero.mp he] at hn
    linarith
  have hd : DifferentiableOn ℂ (fun w : ℂ => (w-r⁻¹)⁻¹) (Metric.closedBall 0 1) := by
    intro w hw
    exact (((hasDerivAt_id w).sub_const r⁻¹).inv (hfar w hw)).differentiableAt.differentiableWithinAt
  have hint := hd.circleIntegral_sub_inv_smul
    (w := r) (by simpa only [Metric.mem_ball,dist_zero_right] using hr)
  let F : ℝ → ℂ := fun θ => (phase θ*I)*((phase θ-r)⁻¹*(phase θ-r⁻¹)⁻¹)
  have hcircle (θ : ℝ) : circleMap 0 1 θ = phase θ := by simp [circleMap,phase]
  have hC : (∫ θ in (0:ℝ)..2*Real.pi, F θ) =
      (2*Real.pi*I:ℂ)*(r-r⁻¹)⁻¹ := by
    simpa only [F,circleIntegral,deriv_circleMap,hcircle,smul_eq_mul] using hint
  have hperiod : Function.Periodic F (2*Real.pi) := by
    intro θ
    have he : phase (θ+2*Real.pi) = phase θ := by
      rw [energy_phase_add]
      simp [phase,Complex.exp_two_pi_mul_I]
    simp only [F,he]
  have hpoint (θ : ℝ) : F θ = -I*(z-(2*Real.cos θ:ℝ))⁻¹ := by
    have hn : ‖phase θ‖ = 1 := by simp [phase,Complex.norm_exp]
    have hw0 : phase θ ≠ 0 := Complex.exp_ne_zero _
    have hwr : phase θ-r ≠ 0 := by
      intro h; have he := congrArg norm (sub_eq_zero.mp h); rw [hn] at he; linarith
    have hwo : phase θ-r⁻¹ ≠ 0 := by
      intro h; have he := congrArg norm (sub_eq_zero.mp h); rw [hn] at he; linarith
    have hfac : z-(2*Real.cos θ:ℝ) =
        -(phase θ)⁻¹*(phase θ-r)*(phase θ-r⁻¹) := by
      rw [← ht,Complex.ofReal_mul,Complex.ofReal_ofNat,← phase_pair θ]
      field_simp [hr0,hw0]
      ring
    dsimp only [F]
    rw [hfac]
    field_simp [hw0,hwr,hwo]
    <;> ring
  have htransport (v : ℝ) : (2/(1+v^2):ℝ) • F (2*Real.arctan v) =
      (-2*I)*((z-2)+(z+2)*(v:ℂ)^2)⁻¹ := by
    have hv : (1+v^2:ℝ) ≠ 0 := by positivity
    have hvC : (1+(v:ℂ)^2) ≠ 0 := by exact_mod_cast hv
    have hcos : Real.cos (2*Real.arctan v) = (1-v^2)/(1+v^2) := by
      rw [Real.cos_two_mul,Real.cos_sq_arctan]
      field_simp [hv]
      <;> ring
    have hD : (z-2)+(z+2)*(v:ℂ)^2 ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      rw [← Complex.ofReal_pow] at hh
      simp only [add_im,sub_im,ofReal_im,mul_im,ofReal_re,
        mul_zero,zero_mul,add_zero,sub_zero] at hh
      norm_num at hh
      nlinarith [mul_pos (by positivity : (0:ℝ) < 1+v^2) hz]
    rw [hpoint,hcos,Complex.real_smul]
    push_cast
    field_simp [hvC,hD]
    <;> ring
  rw [cayley_contour_substitution F hperiod] at hC
  simp_rw [htransport] at hC
  rw [integral_const_mul,show r-r⁻¹ = -(r⁻¹-r) by ring,inv_neg] at hC
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := by simp
  apply (mul_left_cancel₀ (show (-2*Real.pi*I:ℂ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI))
  calc
    _ = (-2*I)*(∫ v : ℝ, ((z-2)+(z+2)*(v:ℂ)^2)⁻¹) := by field_simp [hpi] <;> ring
    _ = _ := by rw [hC]; ring

end HarperSquare.BlockSteps

