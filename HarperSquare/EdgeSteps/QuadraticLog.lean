import HarperSquare.FoldProofs.Elementary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

/-- Proposition 9.1, Step 4: retain the quadratic denominator in the
distance from the end of the angular interval. -/
lemma quadratic_endpoint_majorant (x : ℝ) (hx : |x| < 1) (hl : 1/2 ≤ |x|)
    (ψ : ℝ) (hψ : ψ ∈ Icc 0 (Real.pi/2)) :
    (delta x ψ)⁻¹ ≤ 4 / Real.sqrt (1-|x|+(Real.pi/2-ψ)^2) := by
  let a := 1-|x|
  let t := Real.pi/2-ψ
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith [hψ.2]
  have hc0 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, hψ.1], hψ.2⟩
  have hc : t ≤ 2*Real.cos ψ := by
    have hj := mul_le_mul_of_nonneg_left (Real.one_sub_mul_le_cos hψ.1 hψ.2)
      Real.pi_div_two_pos.le
    have hp := mul_le_mul_of_nonneg_right
      (show Real.pi/2 ≤ 2 by linarith [Real.pi_lt_four]) hc0
    have he : Real.pi/2*(1-2/Real.pi*ψ) = t := by dsimp [t]; field_simp
    rw [he] at hj
    linarith
  have hx2 : 1/4 ≤ x^2 := by nlinarith [sq_abs x, sq_nonneg (|x|-1/2)]
  have ha2 : a ≤ 1-x^2 := by dsimp [a]; nlinarith [sq_abs x, abs_nonneg x]
  have hbase : (a+t^2)/16 ≤ 1-x^2*Real.sin ψ^2 := by
    have hm := mul_le_mul_of_nonneg_right hx2 (sq_nonneg (Real.cos ψ))
    nlinarith [Real.sin_sq_add_cos_sq ψ,
      congrArg (fun z : ℝ => x^2*z) (Real.sin_sq_add_cos_sq ψ)]
  have hs : 0 ≤ 1-x^2*Real.sin ψ^2 := by nlinarith [sq_nonneg t]
  have hr := Real.sq_sqrt hs
  have hrt := Real.sq_sqrt (show 0 ≤ a+t^2 by positivity)
  have hd : Real.sqrt (a+t^2) ≤ 4*delta x ψ := by
    unfold delta
    nlinarith [Real.sqrt_nonneg (1-x^2*Real.sin ψ^2), Real.sqrt_nonneg (a+t^2)]
  have hd0 : 0 < delta x ψ := by unfold delta; exact Real.sqrt_pos.mpr (by nlinarith)
  change (delta x ψ)⁻¹ ≤ 4/Real.sqrt (a+t^2)
  apply (inv_le_iff_one_le_mul₀ hd0).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < a+t^2))).mpr (by nlinarith)

/-- Proposition 9.1, Step 4: split at sqrt(a); the first region contributes
one, and on the second region the reciprocal quadratic root is at most 1/t. -/
lemma quadratic_integral_split (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ t in (0:ℝ)..Real.pi/2, (Real.sqrt (a+t^2))⁻¹) ≤
      1+Real.log (Real.pi/2)-Real.log (Real.sqrt a) := by
  let b := Real.sqrt a
  let L := Real.pi/2
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hb1 : b ≤ 1 := by dsimp [b]; exact Real.sqrt_le_one.mpr ha1
  have hL : 1 < L := by dsimp [L]; linarith [Real.pi_gt_three]
  have hc : Continuous (fun t : ℝ => (Real.sqrt (a+t^2))⁻¹) :=
    (Real.continuous_sqrt.comp (by fun_prop)).inv₀ (fun t =>
      (Real.sqrt_pos.mpr (by positivity : 0 < a+t^2)).ne')
  have hnear : (∫ t in (0:ℝ)..b, (Real.sqrt (a+t^2))⁻¹) ≤ 1 := by
    have hh := intervalIntegral.integral_mono_on hb.le (hc.intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (c := b⁻¹)) (fun t _ =>
        (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity : 0 < a+t^2)) hb).mpr
          (Real.sqrt_le_sqrt (show a ≤ a+t^2 by nlinarith)))
    simpa only [one_div, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_inv_cancel₀ hb.ne'] using hh
  have hfar : (∫ t in b..L, (Real.sqrt (a+t^2))⁻¹) ≤ Real.log L-Real.log b := by
    have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume b L :=
      ((continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc b L)).inv₀ (fun t ht => (show t ≠ 0 by
        have := ht.1; linarith))).intervalIntegrable_of_Icc (by linarith)
    have hh := intervalIntegral.integral_mono_on (show b ≤ L by linarith)
      (hc.intervalIntegrable _ _) hi (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hb ht.1
        apply (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity : 0 < a+t^2)) ht0).mpr
        calc
          t = Real.sqrt (t^2) := (Real.sqrt_sq ht0.le).symm
          _ ≤ Real.sqrt (a+t^2) := Real.sqrt_le_sqrt (by linarith))
    rw [integral_inv_of_pos hb (by linarith), Real.log_div (by linarith) hb.ne'] at hh
    exact hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b L)]
  change _ ≤ 1+Real.log L-Real.log b
  linarith

/-- Equation (9.4), the large-|x| case, by the quadratic comparison and
the two regions of the printed proof. -/
lemma elliptic_large_bound (x : ℝ) (hx : |x| < 1) (hl : 1/2 ≤ |x|) :
    M x ≤ 16*(Real.log (1+Real.pi/2)+|Real.log (1-|x|)|) := by
  let a := 1-|x|
  let L := Real.pi/2
  let A := Real.log (1+L)
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [abs_nonneg x]
  have hL : 1 < L := by dsimp [L]; linarith [Real.pi_gt_three]
  have hA : 1/2 ≤ A := by
    have hb := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 1+L by linarith)
    norm_num at hb
    dsimp [A]
    linarith
  have hc : Continuous (fun ψ : ℝ => 4/Real.sqrt (a+(L-ψ)^2)) :=
    continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      (fun ψ => (Real.sqrt_pos.mpr (by positivity : 0 < a+(L-ψ)^2)).ne')
  have hi := (elliptic_integrand_continuous x hx).intervalIntegrable (μ := volume) 0 L
  have hb := intervalIntegral.integral_mono_on (by linarith : 0 ≤ L) hi
    (hc.intervalIntegrable _ _) (fun ψ hψ => quadratic_endpoint_majorant x hx hl ψ hψ)
  have he : (∫ ψ in (0:ℝ)..L, 4/Real.sqrt (a+(L-ψ)^2)) =
      4*(∫ t in (0:ℝ)..L, (Real.sqrt (a+t^2))⁻¹) := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    congr 1
    simpa using intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => (Real.sqrt (a+t^2))⁻¹) L (a := 0) (b := L)
  rw [he] at hb
  have hs := quadratic_integral_split a ha ha1
  have hlog : Real.log L ≤ A := Real.log_le_log (by linarith) (by linarith)
  have hroot : -Real.log (Real.sqrt a) ≤ |Real.log a| := by
    rw [Real.log_sqrt ha.le]
    linarith [neg_le_abs (Real.log a), abs_nonneg (Real.log a)]
  have hbound : (∫ ψ in (0:ℝ)..L, (delta x ψ)⁻¹) ≤ 4*(1+A+|Real.log a|) := by
    nlinarith
  unfold M K
  change (2/Real.pi)*(∫ ψ in (0:ℝ)..L, (delta x ψ)⁻¹) ≤ _
  calc
    _ ≤ (2/Real.pi)*(4*(1+A+|Real.log a|)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (8/3:ℝ)*(1+A+|Real.log a|) := by
      have hp : 8/Real.pi ≤ (8/3:ℝ) := by
        apply (div_le_iff₀ Real.pi_pos).mpr
        linarith [Real.pi_gt_three]
      convert mul_le_mul_of_nonneg_right hp
        (show 0 ≤ 1+A+|Real.log a| by positivity) using 1 <;> ring
    _ ≤ 16*(A+|Real.log a|) := by nlinarith [abs_nonneg (Real.log a)]

end HarperSquare.EdgeSteps
