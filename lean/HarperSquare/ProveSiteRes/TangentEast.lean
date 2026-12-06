import HarperSquare.BlockSteps.TangentContour
import HarperSquare.ProveSiteRes.AngleResidue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem cosine_twice_arctan (v : ℝ) :
    Real.cos (2*Real.arctan v) = (1-v^2)/(1+v^2) := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  have hv : (1+v^2:ℝ) ≠ 0 := by positivity
  field_simp [hv]
  <;> ring

/-- A.2 Step 2: the printed substitution υ=tan(γ/2), with its
Jacobian and full real range. The endpoints ±π are null. -/
theorem tangent_half_angle_integral (z : ℂ) (hz : 0 < z.im) :
    (2*Real.pi:ℂ)⁻¹*(∫ θ in (-Real.pi)..Real.pi, (z-(2*Real.cos θ:ℝ))⁻¹) =
      (Real.pi:ℂ)⁻¹*(∫ v : ℝ, ((z-2)+(z+2)*(v:ℂ)^2)⁻¹) := by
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
    (fun v _ => (hd v).hasDerivWithinAt) hm (fun θ => (z-(2*Real.cos θ:ℝ))⁻¹)
  have hp (v : ℝ) : |2/(1+v^2)| • (z-(2*Real.cos (f v):ℝ))⁻¹ =
      2*((z-2)+(z+2)*(v:ℂ)^2)⁻¹ := by
    have hv : (1+v^2:ℝ) ≠ 0 := by positivity
    have hvC : (1+(v:ℂ)^2) ≠ 0 := by exact_mod_cast hv
    have hD : (z-2)+(z+2)*(v:ℂ)^2 ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      have hv' : (1+v^2)*z.im > 0 := mul_pos (by positivity) hz
      rw [← Complex.ofReal_pow] at hi
      simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,
        Complex.ofReal_re,
        mul_zero,zero_mul,add_zero,sub_zero] at hi
      norm_num at hi
      nlinarith
    rw [abs_of_pos (by positivity : (0:ℝ) < 2/(1+v^2)),Complex.real_smul]
    dsimp [f]
    rw [cosine_twice_arctan]
    push_cast
    field_simp [hvC,hD]
    <;> ring
  rw [him,setIntegral_univ] at hj
  simp_rw [hp] at hj
  rw [integral_const_mul] at hj
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo,hj]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  <;> ring

/-- A.2's upper half-plane pole and its Cayley compactification.
The compactified contour in AngleResidue therefore encloses exactly the
printed pole i√(z−2)/√(z+2). -/
theorem tangent_upper_pole (z : ℂ) (hz : 0 < z.im) :
    let a := Complex.sqrt (z-2)
    let b := Complex.sqrt (z+2)
    0 < (Complex.I*a/b).im ∧
      (z-2)+(z+2)*(Complex.I*a/b)^2 = 0 ∧
      (1+Complex.I*(Complex.I*a/b))/(1-Complex.I*(Complex.I*a/b)) = (b-a)/(b+a) := by
  dsimp only
  let a := Complex.sqrt (z-2)
  let b := Complex.sqrt (z+2)
  have ha := upper_sqrt_quadrant (z-2) (by simpa using hz)
  have hb := upper_sqrt_quadrant (z+2) (by simpa using hz)
  change 0 < a.re ∧ 0 < a.im at ha
  change 0 < b.re ∧ 0 < b.im at hb
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simpa using hb.1
  have hab : b+a ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.zero_re] at hh
    linarith [ha.1,hb.1]
  have ha2 : a^2 = z-2 := complex_sqrt_square _
  have hb2 : b^2 = z+2 := complex_sqrt_square _
  change 0 < (Complex.I*a/b).im ∧
    (z-2)+(z+2)*(Complex.I*a/b)^2 = 0 ∧
    (1+Complex.I*(Complex.I*a/b))/(1-Complex.I*(Complex.I*a/b)) = (b-a)/(b+a)
  refine ⟨?_,?_,?_⟩
  · rw [Complex.div_im]
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_sub,zero_add]
    rw [← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hb0)
    nlinarith [mul_pos ha.1 hb.1,mul_pos ha.2 hb.2]
  · rw [div_pow,mul_pow,Complex.I_sq]
    rw [← hb2,ha2]
    field_simp [hb0]
    <;> ring
  · have hden : 1-Complex.I*(Complex.I*a/b) = (b+a)/b := by
      field_simp [hb0]
      <;> simp [Complex.I_sq] <;> ring
    rw [hden]
    field_simp [hb0,hab]
    <;> simp [Complex.I_sq] <;> ring

/-- A.2 Step 2: the tangent-half-angle rational integral is evaluated
by its single upper pole, using the Cayley-compactified Cauchy contour
transport in BlockSteps. Both principal roots are retained. -/
theorem tangent_east_green (z : ℂ) (hz : 0 < z.im) :
    (2*Real.pi:ℂ)⁻¹*(∫ θ in (0:ℝ)..2*Real.pi, (z-(2*Real.cos θ:ℝ))⁻¹) =
      (Real.pi:ℂ)⁻¹*(∫ v : ℝ, ((z-2)+(z+2)*(v:ℂ)^2)⁻¹) ∧
    (Real.pi:ℂ)⁻¹*(∫ v : ℝ, ((z-2)+(z+2)*(v:ℂ)^2)⁻¹) =
      (Complex.sqrt (z-2)*Complex.sqrt (z+2))⁻¹ := by
  have hp : Function.Periodic (fun θ : ℝ => (z-(2*Real.cos θ:ℝ))⁻¹) (2*Real.pi) := by
    intro θ; dsimp only; rw [Real.cos_add_two_pi]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add,show -Real.pi+2*Real.pi = Real.pi by ring] at hshift
  have hsub := tangent_half_angle_integral z hz
  rw [hshift] at hsub
  -- A.2 Step 2: transport the tangent contour to the circle, carrying
  -- its upper pole and its residue; do not evaluate the angular integral.
  obtain ⟨r,hr0,_,ht,hD⟩ := upper_cosine_root z hz 1 (by norm_num)
  simp only [Complex.ofReal_one,mul_one,one_mul,Complex.ofReal_ofNat] at ht hD
  obtain ⟨hp,_,himage⟩ := tangent_upper_pole z hz
  have hr := BlockSteps.tangent_cayley_root_identity z r ht hD hz
  have hcay : r = (1+Complex.I*(Complex.I*Complex.sqrt (z-2)/Complex.sqrt (z+2)))/
      (1-Complex.I*(Complex.I*Complex.sqrt (z-2)/Complex.sqrt (z+2))) :=
    hr.trans himage.symm
  have hres := BlockSteps.tangent_residue_via_cayley z hz
    (Complex.I*Complex.sqrt (z-2)/Complex.sqrt (z+2)) r hp hcay hr0 ht
  rw [hD] at hres
  exact ⟨hsub,hres⟩

end HarperSquare.ProveSiteRes

