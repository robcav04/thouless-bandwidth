import HarperSquare.ExampleProofs.SineIntegral
import HarperSquare.LayerProofs.Legendre
import HarperSquare.FoldProofs.ReferenceSeries
import Mathlib.Analysis.Analytic.Uniqueness

/-! Proposition 8.2, Step 2: sum the angular powers, evaluate the
generating integral, and identify its Legendre coefficients. The recurrence
for the angular integrals is deliberately absent from this proof. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.LayerSteps

def angularPower (a : ℝ) (n : ℕ) : ℂ :=
  (2*Real.pi:ℂ)⁻¹ * ∫ α in (0:ℝ)..2*Real.pi,
    ((a:ℂ)-Complex.I*(Real.sqrt (1-a^2):ℂ)*(Real.sin α:ℂ))^n

def generatingIntegral (a t : ℝ) : ℂ :=
  (2*Real.pi:ℂ)⁻¹ * ∫ α in (0:ℝ)..2*Real.pi,
    (1-(a:ℂ)*t+Complex.I*(Real.sqrt (1-a^2):ℂ)*t*(Real.sin α:ℂ))⁻¹

/-- The geometric series is dominated uniformly in α by (2|t|)^n.
This justifies the sum/integral interchange in the printed display. -/
theorem angular_generating_sum (a t : ℝ) (ha : |a| ≤ 1) (ht : |t| < 1/4) :
    HasSum (fun n => angularPower a n*(t:ℂ)^n) (generatingIntegral a t) := by
  let F (α : ℝ) : ℂ := (a:ℂ)-Complex.I*(Real.sqrt (1-a^2):ℂ)*(Real.sin α:ℂ)
  have hs : Real.sqrt (1-a^2) ≤ 1 := by
    apply (Real.sqrt_le_one).mpr
    nlinarith
  have hF (α : ℝ) : ‖F α‖ ≤ 2 := by
    have hb := norm_sub_le (a:ℂ) (Complex.I*(Real.sqrt (1-a^2):ℂ)*(Real.sin α:ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
    have hh := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α) (Real.sqrt_nonneg (1-a^2))
    dsimp [F]
    linarith
  have hgeo : Summable (fun n : ℕ => (2*|t|)^n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hsum (α : ℝ) : HasSum (fun n : ℕ => (F α*(t:ℂ))^n) (1-F α*t)⁻¹ := by
    apply hasSum_geometric_of_norm_lt_one
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hF α) (abs_nonneg t)).trans_lt (by linarith)
  have hh := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 2*Real.pi)
    (F := fun (n : ℕ) (α : ℝ) => (F α*(t:ℂ))^n)
    (f := fun α => (1-F α*t)⁻¹)
    (bound := fun (n : ℕ) (_ : ℝ) => (2*|t|)^n)
    (fun n => (by dsimp [F]; fun_prop : Continuous (fun α : ℝ => (F α*(t:ℂ))^n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall (fun α _ => by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hF α) (abs_nonneg t)) n))
    (Eventually.of_forall (fun _ _ => hgeo)) intervalIntegrable_const
    (Eventually.of_forall (fun α _ => hsum α))
  have hm := hh.mul_left (2*Real.pi:ℂ)⁻¹
  convert hm using 1
  · funext n
    simp only [angularPower, mul_pow, intervalIntegral.integral_mul_const]
    dsimp [F]
    ring
  · apply congrArg (fun v : ℂ => (2*Real.pi:ℂ)⁻¹*v)
    apply intervalIntegral.integral_congr
    intro α _
    dsimp [F]
    congr 1
    ring

/-- Pair α with 2π-α. The imaginary part cancels, and the remaining
quadratic trigonometric integral evaluates to 1/sqrt(A²+B²). This is the
evaluation of the generating integral, not a recurrence for angular powers. -/
theorem imaginary_sine_integral (A B : ℝ) (hA : 0 < A) :
    (2*Real.pi:ℂ)⁻¹ * (∫ α in (0:ℝ)..2*Real.pi,
      ((A:ℂ)+Complex.I*B*(Real.sin α:ℂ))⁻¹) =
        ((Real.sqrt (A^2+B^2))⁻¹:ℝ) := by
  let H (α : ℝ) : ℂ := ((A:ℂ)+Complex.I*B*(Real.sin α:ℂ))⁻¹
  let Hm (α : ℝ) : ℂ := ((A:ℂ)-Complex.I*B*(Real.sin α:ℂ))⁻¹
  have hden (α : ℝ) : (A:ℂ)+Complex.I*B*(Real.sin α:ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdenm (α : ℝ) : (A:ℂ)-Complex.I*B*(Real.sin α:ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hH : Continuous H := (by fun_prop : Continuous
      (fun α : ℝ => (A:ℂ)+Complex.I*B*(Real.sin α:ℂ))).inv₀ hden
  have hHm : Continuous Hm := (by fun_prop : Continuous
      (fun α : ℝ => (A:ℂ)-Complex.I*B*(Real.sin α:ℂ))).inv₀ hdenm
  have hr : (∫ α in (0:ℝ)..2*Real.pi, H α) = ∫ α in (0:ℝ)..2*Real.pi, Hm α := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2*Real.pi) H (2*Real.pi)
    simp only [sub_zero, sub_self] at h
    have he : (fun α => H (2*Real.pi-α)) = Hm := by
      funext α
      change ((A:ℂ)+Complex.I*B*(Real.sin (2*Real.pi-α):ℂ))⁻¹ = _
      rw [Real.sin_two_pi_sub]
      simp only [Hm, Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
    rw [he] at h
    exact h.symm
  have he (α : ℝ) : H α+Hm α =
      (2*A:ℝ)*(((A^2*Real.cos α^2+(A^2+B^2)*Real.sin α^2)⁻¹:ℝ):ℂ) := by
    have hq : A^2*Real.cos α^2+(A^2+B^2)*Real.sin α^2 = A^2+B^2*Real.sin α^2 := by
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hn : A^2+B^2*Real.sin α^2 ≠ 0 := by nlinarith [sq_pos_of_pos hA, sq_nonneg (B*Real.sin α)]
    dsimp [H, Hm]
    rw [hq]
    rw [← Complex.ofReal_mul]
    apply Complex.ext <;>
      simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one,
        add_zero, zero_add, sub_zero, zero_sub, neg_sq, mul_pow, div_eq_mul_inv] <;> ring
  have hi := intervalIntegral.integral_add (μ := volume) (hH.intervalIntegrable 0 (2*Real.pi))
    (hHm.intervalIntegrable 0 (2*Real.pi))
  simp_rw [he] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    ExampleProofs.reciprocal_quadratic_full (A^2) (A^2+B^2)
      (sq_pos_of_pos hA) (by nlinarith [sq_pos_of_pos hA, sq_nonneg B]), ← hr] at hi
  have hs : Real.sqrt (A^2*(A^2+B^2)) = A*Real.sqrt (A^2+B^2) := by
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  rw [hs] at hi
  have hpi : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne'
  have hAr : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hsr : (Real.sqrt (A^2+B^2):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hA, sq_nonneg B])).ne'
  push_cast at hi ⊢
  dsimp [H] at hi
  let v : ℂ := ∫ α in (0:ℝ)..2*Real.pi,
    ((A:ℂ)+Complex.I*B*(Real.sin α:ℂ))⁻¹
  have hv : v = (2*Real.pi:ℂ)/(Real.sqrt (A^2+B^2):ℂ) := by
    apply (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0))
    calc
      2*v = v+v := by ring
      _ = (2*(A:ℂ))*((2*Real.pi:ℂ)/((A:ℂ)*(Real.sqrt (A^2+B^2):ℂ))) := hi.symm
      _ = 2*((2*Real.pi:ℂ)/(Real.sqrt (A^2+B^2):ℂ)) := by
        field_simp [hAr, hsr] <;> ring
  simp only [← Complex.ofReal_sin]
  change (2*Real.pi:ℂ)⁻¹*v=(Real.sqrt (A^2+B^2):ℂ)⁻¹
  rw [hv]
  field_simp [hpi, hsr]

/-- The second equality in the generating display of Proposition 8.2. -/
theorem generatingIntegral_value (a t : ℝ) (ha : |a| ≤ 1) (ht : |t| < 1/4) :
    generatingIntegral a t = ((Real.sqrt (1-2*a*t+t^2))⁻¹:ℝ) := by
  have hA : 0 < 1-a*t := by
    have hh : |a*t| ≤ |t| := by rw [abs_mul]; nlinarith [abs_nonneg t]
    linarith [le_abs_self (a*t)]
  have he : (1-a*t)^2+(Real.sqrt (1-a^2)*t)^2 = 1-2*a*t+t^2 := by
    rw [mul_pow, Real.sq_sqrt (by have hh := abs_le.mp ha; nlinarith)]
    ring
  convert imaginary_sine_integral (1-a*t) (Real.sqrt (1-a^2)*t) hA using 1
  · simp only [generatingIntegral]
    congr 2
    funext α
    push_cast
    congr 1
    ring
  · rw [he]

end HarperSquare.LayerSteps
