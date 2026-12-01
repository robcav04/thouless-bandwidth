import HarperSquare.ProveSiteRes.CentralBoundary
import HarperSquare.ProveSiteRes.FreeSymmetry
import HarperSquare.ProveSiteRes.Composition

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

def shiftedSquareLaw (t : ℝ) : Measure ℝ :=
  Measure.map (fun s : ℝ => s-t) squareSiteLaw

theorem shifted_square_finite (t : ℝ) : IsFiniteMeasure (shiftedSquareLaw t) := by
  haveI : IsProbabilityMeasure squareSiteLaw := free_probability
  unfold shiftedSquareLaw
  infer_instance

theorem shifted_square_no_atom (t : ℝ) : shiftedSquareLaw t {0} = 0 := by
  rw [shiftedSquareLaw,Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have he : (fun s : ℝ => s-t) ⁻¹' {0} = {t} := by
    ext s
    simp only [mem_preimage,mem_singleton_iff,sub_eq_zero]
  rw [he]
  exact free_no_atoms t

theorem shifted_square_green (t : ℝ) (z : ℂ) :
    (∫ s : ℝ, (z-s)⁻¹ ∂shiftedSquareLaw t) = squareSiteGreen ((t:ℂ)+z) := by
  rw [shiftedSquareLaw,integral_map (by fun_prop) (by fun_prop),squareSiteGreen]
  apply integral_congr_ae
  filter_upwards with s
  push_cast
  congr 1
  ring

/-- A.1 Step 3: the O(y²) polynomial argument shift and O(y) multiplier
are harmless at an atomless ordinary level. This is the printed resolvent
identity estimate, translated from the centre to t. -/
theorem ordinary_curve_comparison (t a : ℝ) (ha : a ≠ 0) (R S : ℝ → ℂ)
    (hR : Continuous R) (hS : Continuous S) :
    Tendsto (fun y : ℝ => centralMultiplier a S y*
      squareSiteGreen ((t:ℂ)+centralArgument a R y)-
        (a:ℂ)*squareSiteGreen ((t:ℂ)+centralLinear a y)) (𝓝[>] 0) (𝓝 0) := by
  haveI := shifted_square_finite t
  obtain ⟨hnonreal,hlim⟩ := central_cauchy_comparison (shiftedSquareLaw t)
    (shifted_square_no_atom t) a ha R S hR hS
  apply hlim.congr'
  filter_upwards [hnonreal,self_mem_nhdsWithin] with y hy hy0
  have hw : (centralLinear a y).im ≠ 0 := by
    simp only [centralLinear,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
    exact mul_ne_zero ha (ne_of_gt hy0)
  have hzint := (cauchy_integrable (shiftedSquareLaw t) _ hy).const_mul (centralMultiplier a S y)
  have hwint := (cauchy_integrable (shiftedSquareLaw t) _ hw).const_mul (a:ℂ)
  unfold centralDifference
  simp only [div_eq_mul_inv]
  rw [integral_sub hzint hwint,integral_const_mul,integral_const_mul,
    shifted_square_green,shifted_square_green]

theorem square_green_conjugate (z : ℂ) :
    squareSiteGreen (conj z) = conj (squareSiteGreen z) := by
  rw [squareSiteGreen,squareSiteGreen,← integral_conj]
  apply integral_congr_ae
  filter_upwards with s
  simp

theorem square_green_real_reflect (t y : ℝ) :
    (squareSiteGreen ((t:ℂ)+Complex.I*(-y))).re =
      (squareSiteGreen ((t:ℂ)+Complex.I*y)).re := by
  have he : (t:ℂ)+Complex.I*(-y) = conj ((t:ℂ)+Complex.I*y) := by simp
  rw [he,square_green_conjugate,Complex.conj_re]

theorem square_green_scaled_real (t a : ℝ) (ha : a ≠ 0)
    (ht : 0 < |t|) (ht4 : |t| < 4) :
    Tendsto (fun y : ℝ => ((a:ℂ)*squareSiteGreen ((t:ℂ)+centralLinear a y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (a*(realSign t*M (t/4)/4))) := by
  have hs : Tendsto (fun y : ℝ => |a| * y) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun y : ℝ => |a| * y) := by fun_prop
      have hh := (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa only [mul_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos (abs_pos.mpr ha) hy
  have hl := Complex.continuous_re.tendsto _ |>.comp ((free_green_boundary t ht ht4).comp hs)
  have hl' := hl.const_mul a
  simp only [Function.comp_def,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at hl'
  apply hl'.congr'
  filter_upwards with y
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change a*(squareSiteGreen ((t:ℂ)+Complex.I*(|a| * y:ℝ))).re =
    a*(squareSiteGreen ((t:ℂ)+Complex.I*(a*y:ℝ))).re
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [abs_of_neg hneg]
    congr 1
    rw [show a*y = -(-a*y) by ring]
    simpa only [Complex.ofReal_neg] using (square_green_real_reflect t (-a*y)).symm
  · rw [abs_of_pos hpos]

theorem ordinary_curve_real_limit (t a : ℝ) (ha : a ≠ 0)
    (ht : 0 < |t|) (ht4 : |t| < 4) (R S : ℝ → ℂ)
    (hR : Continuous R) (hS : Continuous S) :
    Tendsto (fun y : ℝ => (centralMultiplier a S y*
      squareSiteGreen ((t:ℂ)+centralArgument a R y)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (a*(realSign t*M (t/4)/4))) := by
  have hc := (Complex.continuous_re.tendsto (0:ℂ)).comp
    (ordinary_curve_comparison t a ha R S hR hS)
  have hv := square_green_scaled_real t a ha ht ht4
  have hh := hc.add hv
  simp only [zero_add,Complex.zero_re,Function.comp_def,Complex.sub_re] at hh
  apply hh.congr'
  filter_upwards with y
  ring

theorem ordinary_polynomial_real_limit (p : ℂ[X]) (E t a : ℝ)
    (hp : p.eval (E:ℂ) = (t:ℂ)) (hder : p.derivative.eval (E:ℂ) = (a:ℂ))
    (ha : a ≠ 0) (ht : 0 < |t|) (ht4 : |t| < 4) :
    Tendsto (fun y : ℝ => (p.derivative.eval ((E:ℂ)+Complex.I*y)*
      squareSiteGreen (p.eval ((E:ℂ)+Complex.I*y))).re)
      (𝓝[>] 0) (𝓝 (a*(realSign t*M (t/4)/4))) := by
  obtain ⟨R,S,hfactor⟩ := polynomial_central_factors (p-Polynomial.C (t:ℂ))
    (E:ℂ) (a:ℂ) (by simpa only [Polynomial.eval_sub,Polynomial.eval_C] using sub_eq_zero.mpr hp)
      (by simpa using hder)
  let r : ℝ → ℂ := fun y => R.eval (Complex.I*y)
  let s : ℝ → ℂ := fun y => S.eval (Complex.I*y)
  have h := ordinary_curve_real_limit t a ha ht ht4 r s
    (by dsimp [r]; fun_prop) (by dsimp [s]; fun_prop)
  apply h.congr'
  filter_upwards with y
  have hf := hfactor (Complex.I*y)
  simp only [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.derivative_sub,
    Polynomial.derivative_C,sub_zero] at hf
  have he : p.eval ((E:ℂ)+Complex.I*y) = (t:ℂ)+centralArgument a r y := by
    rw [sub_eq_iff_eq_add.mp hf.1]
    dsimp [centralArgument,centralLinear,r]
    push_cast
    ring
  rw [hf.2,he]
  rfl

theorem harper_ordinary_real_limit (f : Flux) (E t : ℝ)
    (hE : (P f).eval E = t) (ht : 0 < |t|) (ht4 : |t| < 4) :
    Tendsto (fun y : ℝ => (harperSiteGreen f ((E:ℂ)+Complex.I*y)).re)
      (𝓝[>] 0) (𝓝 (((P f).derivative.eval E)*(realSign t*M (t/4)/4)/(f.q:ℝ))) := by
  let p : ℂ[X] := (P f).map (algebraMap ℝ ℂ)
  let a : ℝ := (P f).derivative.eval E
  have hband : t/4 ∈ band := by
    have h := abs_lt.mp ht4
    constructor <;> linarith
  have hm : E ∈ levelRoots f (t/4) := by rw [mem_levelRoots_iff,hE]; ring
  have ha : a ≠ 0 := ((prop1_simple_roots f (t/4) hband).2 E hm).2
  have hp : p.eval (E:ℂ) = (t:ℂ) := by
    dsimp [p]
    rw [real_to_complex]
    simpa only [Complex.ofRealHom_eq_coe,hE] using
      (Polynomial.eval_map_apply (p := P f) Complex.ofRealHom E)
  have hder : p.derivative.eval (E:ℂ) = (a:ℂ) := by
    dsimp [p,a]
    rw [Polynomial.derivative_map,real_to_complex]
    simpa only [Complex.ofRealHom_eq_coe] using
      (Polynomial.eval_map_apply (p := (P f).derivative) Complex.ofRealHom E)
  have h := (ordinary_polynomial_real_limit p E t a hp hder ha ht ht4).div_const (f.q:ℝ)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hz : ¬ ∃ e ∈ fullSpectrum f, (E:ℂ)+Complex.I*y = (e:ℂ) := by
    rintro ⟨e,_,he⟩
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] at hi
    exact (ne_of_gt hy) hi
  have hc := magnetic_green_composition f ((E:ℂ)+Complex.I*y) hz
  change harperSiteGreen f ((E:ℂ)+Complex.I*y) = _ at hc
  simp only [← Polynomial.eval_map,← Polynomial.derivative_map] at hc
  rw [hc]
  have he : ((P f).map (algebraMap ℝ ℂ)).derivative.eval ((E:ℂ)+Complex.I*y)/(f.q:ℂ)*
      freeGreen (((P f).map (algebraMap ℝ ℂ)).eval ((E:ℂ)+Complex.I*y)) =
      (p.derivative.eval ((E:ℂ)+Complex.I*y)*squareSiteGreen (p.eval ((E:ℂ)+Complex.I*y)))/(f.q:ℂ) := by
    dsimp [p]
    change _*squareSiteGreen _ = _
    ring
  have hqcast : (f.q:ℂ) = ((f.q:ℝ):ℂ) := by push_cast; rfl
  rw [he,hqcast,Complex.div_ofReal_re]

theorem harper_ordinary_readout (f : Flux) (E t : ℝ)
    (hE : (P f).eval E = t) (ht : 0 < |t|) (ht4 : |t| < 4) :
    Tendsto (fun y : ℝ => 4*rootWeight f E*
      |(harperSiteGreen f ((E:ℂ)+Complex.I*y)).re|)
      (𝓝[>] 0) (𝓝 (M (t/4))) := by
  have h := (harper_ordinary_real_limit f E t hE ht ht4).abs.const_mul (4*rootWeight f E)
  have hband : t/4 ∈ band := by
    have hh := abs_lt.mp ht4
    constructor <;> linarith
  have hm : E ∈ levelRoots f (t/4) := by rw [mem_levelRoots_iff,hE]; ring
  have ha : (P f).derivative.eval E ≠ 0 := ((prop1_simple_roots f (t/4) hband).2 E hm).2
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hM : 0 < M (t/4) := reference_positive _ hband
  have hs : |realSign t| = 1 := by
    rcases lt_or_gt_of_ne (abs_pos.mp ht) with hn | hp
    · simp [realSign,not_lt.mpr hn.le,hn]
    · simp [realSign,hp]
  convert h using 1
  rw [rootWeight,abs_div,abs_mul,abs_div,abs_mul,hs,abs_of_pos hM,
    abs_of_pos hq,abs_of_pos (by norm_num : (0:ℝ)<4)]
  field_simp

end HarperSquare.ProveSiteRes
