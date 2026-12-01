import HarperSquare.Supplement
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Topology ComplexConjugate
open MeasureTheory Set
namespace HarperSquare.MainSteps

/-- (3.7), odd case: expand the square on the unit circle. -/
lemma unit_signed_square (A : ℂ) (hi : A⁻¹ = conj A) (hn : ‖A‖^2 = 1) :
    (A+A⁻¹)/2-1 = -((‖A-1‖^2:ℝ):ℂ)/2 := by
  rw [hi]
  have hn' : A.re^2+A.im^2 = 1 := by
    rw [Complex.sq_norm] at hn
    simpa only [Complex.normSq_apply,← pow_two] using hn
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.add_re,Complex.conj_re,
      Complex.one_re,Complex.neg_re,Complex.ofReal_re,Complex.sq_norm,Complex.normSq_apply,
      Complex.sub_im,Complex.one_im]
    nlinarith
  · simp [← Complex.ofReal_pow]

/-- (3.7), even case: expand the two positive reciprocal square roots. -/
lemma positive_signed_square (a : ℝ) (ha : 0 < a) :
    (a+a⁻¹)/2-1 = (Real.sqrt a-(Real.sqrt a)⁻¹)^2/2 := by
  have hs := Real.sq_sqrt ha.le
  have hn : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [ha.ne',hn]
  rw [hs]
  ring

lemma cayley_injective {w v : ℂ} (hw : w ≠ 1) (hv : v ≠ 1)
    (he : (1+w)/(1-w) = (1+v)/(1-v)) : w = v := by
  have hh := (div_eq_div_iff (sub_ne_zero.mpr hw.symm) (sub_ne_zero.mpr hv.symm)).mp he
  linear_combination hh/2

lemma imaginary_cayley_unit (w : ℂ) (hw : w.re = 0) :
    ‖(1+w)/(1-w)‖^2 = 1 := by
  rw [Complex.sq_norm,Complex.normSq_div]
  simp [Complex.normSq_apply,hw]
  nlinarith [mul_self_nonneg w.im]

lemma imaginary_cayley_inverse (w : ℂ) (hw : w.re = 0) :
    ((1+w)/(1-w))⁻¹ = conj ((1+w)/(1-w)) := by
  have hc : conj w = -w := by apply Complex.ext <;> simp [hw]
  simp [_root_.map_div,hc,sub_eq_add_neg]

lemma sqrt_residual_ne_zero (a : ℝ) (ha : 0 < a) (hne : a ≠ 1) :
    Real.sqrt a-(Real.sqrt a)⁻¹ ≠ 0 := by
  intro he
  have hn := (Real.sqrt_pos.mpr ha).ne'
  have hh := congrArg (fun t : ℝ => t*Real.sqrt a) he
  rw [sub_mul,inv_mul_cancel₀ hn,zero_mul] at hh
  rw [← pow_two,Real.sq_sqrt ha.le] at hh
  exact hne (sub_eq_zero.mp hh)

/-- Strictness in (3.7): continuity and a nonzero square at one time. -/
lemma square_integral_pos (T : ℝ) (hT : 0 < T) (h : ℝ → ℝ)
    (hc : Continuous h) (hne : ∃ v ∈ Icc 0 T, h v ≠ 0) :
    0 < ∫ v in (0:ℝ)..T, (h v)^2 := by
  apply intervalIntegral.integral_pos hT (hc.pow 2).continuousOn
    (fun v _ => sq_nonneg _)
  obtain ⟨v,hv,hn⟩ := hne
  exact ⟨v,hv,sq_pos_of_ne_zero hn⟩

lemma cayley_continuous {f : Flux} {x : ℝ} (Γ : RotationCircle f x) :
    Continuous (fun v => (1+Γ.w v)/(1-Γ.w v)) := by
  apply (continuous_const.add Γ.continuous).div (continuous_const.sub Γ.continuous)
  intro v he
  have hw : Γ.w v = 1 := (sub_eq_zero.mp he).symm
  have hd := Γ.disk v
  simpa [hw] using hd

lemma cayley_varies {f : Flux} {x : ℝ} (Γ : RotationCircle f x) :
    ∃ v ∈ Icc 0 Γ.T, (1+Γ.w v)/(1-Γ.w v) ≠ 1 := by
  obtain ⟨a,ha,b,hb,hab⟩ := Γ.varies
  have hn (v : ℝ) : Γ.w v ≠ 1 := by
    intro he
    have hh := Γ.disk v
    simpa [he] using hh
  by_cases he : (1+Γ.w a)/(1-Γ.w a) = 1
  · refine ⟨b,hb,fun he' => hab ?_⟩
    exact cayley_injective (hn a) (hn b) (he.trans he'.symm)
  · exact ⟨a,ha,he⟩

lemma odd_square_integral_pos {f : Flux} {x : ℝ} (Γ : RotationCircle f x) :
    0 < ∫ v in (0:ℝ)..Γ.T, ‖(1+Γ.w v)/(1-Γ.w v)-1‖^2 := by
  apply square_integral_pos Γ.T Γ.positive_period _
    (((cayley_continuous Γ).sub continuous_const).norm)
  obtain ⟨v,hv,hn⟩ := cayley_varies Γ
  exact ⟨v,hv,norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)⟩

lemma real_cayley_positive {f : Flux} {x : ℝ} (Γ : RotationCircle f x)
    (hq : Even f.q) (v : ℝ) : 0 < ((1+Γ.w v)/(1-Γ.w v)).re := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (Γ.w v)).trans_lt (Γ.disk v))
  have he : Γ.w v = ((Γ.w v).re:ℂ) := by
    apply Complex.ext <;> simp [Γ.even_real hq v]
  rw [he]
  simp only [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub,
    ← Complex.ofReal_div,Complex.ofReal_re]
  exact div_pos (by linarith [hr.1]) (by linarith [hr.2])

lemma even_square_integral_pos {f : Flux} {x : ℝ} (Γ : RotationCircle f x)
    (hq : Even f.q) :
    0 < ∫ v in (0:ℝ)..Γ.T,
      (Real.sqrt ((1+Γ.w v)/(1-Γ.w v)).re-
        (Real.sqrt ((1+Γ.w v)/(1-Γ.w v)).re)⁻¹)^2 := by
  have hc := (Complex.continuous_re.comp (cayley_continuous Γ)).sqrt
  apply square_integral_pos Γ.T Γ.positive_period _
    (hc.sub (hc.inv₀ (fun v => (Real.sqrt_pos.mpr (real_cayley_positive Γ hq v)).ne')))
  obtain ⟨v,hv,hn⟩ := cayley_varies Γ
  refine ⟨v,hv,sqrt_residual_ne_zero _ (real_cayley_positive Γ hq v) ?_⟩
  intro he
  apply hn
  apply Complex.ext
  · simpa using he
  · simp [Complex.div_im,Γ.even_real hq v]

end HarperSquare.MainSteps
