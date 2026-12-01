import HarperSquare.ProveSiteRes.QuarterBoundary

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

/-- A.1 Step 2, the substitution sin φ=(a/b) sin ψ on the nonzero
arc. The real square-root convention clips the other arc to zero. -/
theorem sine_arc_substitution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    (∫ φ in (0:ℝ)..Real.pi/2, (Real.sqrt (a^2-b^2*Real.sin φ^2))⁻¹) = K (a/b)/b ∧
    IntervalIntegrable (fun φ : ℝ => (Real.sqrt (a^2-b^2*Real.sin φ^2))⁻¹)
      volume 0 (Real.pi/2) := by
  have hratio : 1 < b/a := (one_lt_div ha).mpr hab
  have he (φ : ℝ) : (Real.sqrt (a^2-b^2*Real.sin φ^2))⁻¹ = (delta (b/a) φ)⁻¹/a := by
    have hf : a^2-b^2*Real.sin φ^2 = a^2*(1-(b/a)^2*Real.sin φ^2) := by
      field_simp
      <;> ring
    rw [hf,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,delta]
    field_simp
  have hr : 1/(b/a) = a/b := by field_simp
  have hk := elliptic_reciprocal_integral (b/a) hratio
  simp_rw [he]
  refine ⟨?_,hk.2.div_const a⟩
  rw [intervalIntegral.integral_div,show (∫ φ in (0:ℝ)..Real.pi/2,
    (delta (b/a) φ)⁻¹) = K (b/a) from rfl,hk.1,hr]
  field_simp

theorem real_arc_substitution (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    (∫ φ in (0:ℝ)..Real.pi/2, (Real.sqrt (t^2-16*Real.cos φ^2))⁻¹) = K (t/4)/4 ∧
    IntervalIntegrable (fun φ : ℝ => (Real.sqrt (t^2-16*Real.cos φ^2))⁻¹)
      volume 0 (Real.pi/2) := by
  have h := sine_arc_substitution t 4 ht (by norm_num) ht4
  have he (φ : ℝ) : (Real.sqrt (t^2-16*Real.cos φ^2))⁻¹ =
      (Real.sqrt (t^2-(4:ℝ)^2*Real.sin (Real.pi/2-φ)^2))⁻¹ := by
    rw [Real.sin_pi_div_two_sub]
    norm_num
  refine ⟨?_,?_⟩
  · simp_rw [he]
    rw [intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => (Real.sqrt (t^2-(4:ℝ)^2*Real.sin φ^2))⁻¹),sub_self,sub_zero]
    exact h.1
  · have hi := h.2.comp_sub_left (Real.pi/2)
    simp only [sub_self,sub_zero] at hi
    exact hi.symm.congr (fun φ _ => (he φ).symm)

theorem imaginary_arc_substitution (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    (∫ φ in (0:ℝ)..Real.pi/2, (Real.sqrt (16*Real.cos φ^2-t^2))⁻¹) =
      K (Real.sqrt (1-(t/4)^2))/4 ∧
    IntervalIntegrable (fun φ : ℝ => (Real.sqrt (16*Real.cos φ^2-t^2))⁻¹)
      volume 0 (Real.pi/2) := by
  let c := Real.sqrt (1-(t/4)^2)
  have hrad : 0 < 1-(t/4)^2 := by nlinarith
  have hc0 : 0 < c := Real.sqrt_pos.mpr hrad
  have hc2 : c^2 = 1-(t/4)^2 := Real.sq_sqrt hrad.le
  have hc1 : c < 1 := by nlinarith [sq_pos_of_pos ht]
  have h := sine_arc_substitution (4*c) 4 (by positivity) (by norm_num) (by linarith)
  have he (φ : ℝ) : 16*Real.cos φ^2-t^2 = (4*c)^2-(4:ℝ)^2*Real.sin φ^2 := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  simp only [mul_div_cancel_left₀ c (by norm_num : (4:ℝ) ≠ 0)] at h
  simp_rw [he]
  exact h

/-- The two arc substitutions in A.1 give the signed real and imaginary
parts for positive levels, after the dominated boundary passage. -/
theorem free_green_positive_boundary (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    Tendsto (fun y : ℝ => freeGreen ((t:ℂ)+Complex.I*y)) (𝓝[>] (0:ℝ))
      (𝓝 (((M (t/4)/4:ℝ):ℂ)-
        Complex.I*(K (Real.sqrt (1-(t/4)^2))/(2*Real.pi):ℝ))) := by
  have hr := real_arc_substitution t ht ht4
  have hi := imaginary_arc_substitution t ht ht4
  have hir : IntervalIntegrable (fun φ : ℝ => (((Real.sqrt (t^2-16*Real.cos φ^2))⁻¹:ℝ):ℂ))
      volume 0 (Real.pi/2) := ⟨hr.2.1.ofReal,hr.2.2.ofReal⟩
  have hii : IntervalIntegrable (fun φ : ℝ => (((Real.sqrt (16*Real.cos φ^2-t^2))⁻¹:ℝ):ℂ))
      volume 0 (Real.pi/2) := ⟨hi.2.1.ofReal,hi.2.2.ofReal⟩
  have he : (2/Real.pi:ℂ)*(∫ φ in (0:ℝ)..Real.pi/2, boundaryQuarter t φ) =
      ((M (t/4)/4:ℝ):ℂ)-Complex.I*(K (Real.sqrt (1-(t/4)^2))/(2*Real.pi):ℝ) := by
    simp only [boundaryQuarter]
    rw [intervalIntegral.integral_sub hir (hii.const_mul Complex.I),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal,hr.1,hi.1,M]
    push_cast
    ring
  rw [← he]
  exact free_green_positive_boundary_integral t ht ht4

end HarperSquare.ProveSiteRes
