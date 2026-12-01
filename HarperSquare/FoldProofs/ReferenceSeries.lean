import HarperSquare.EllipticTools
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem bin_nonnegative (n : ℕ) : 0 ≤ bin n := by unfold bin; positivity

theorem bin_le_one (n : ℕ) : bin n ≤ 1 := by
  unfold bin
  apply (div_le_one (by positivity : (0:ℝ) < 4^n)).mpr
  exact_mod_cast Nat.centralBinom_le_four_pow n

theorem bin_succ (n : ℕ) :
    (n+1:ℝ)*bin (n+1) = (2*n+1)/2*bin n := by
  have hh := congrArg (fun k : ℕ => (k:ℝ)) (Nat.succ_mul_centralBinom_succ n)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.centralBinom] at hh
  unfold bin
  rw [pow_succ]
  field_simp
  nlinarith only [hh]

theorem choose_step (a : ℝ) (n : ℕ) :
    (n+1:ℝ)*Ring.choose a (n+1) = Ring.choose a n*(a-n) := by
  have h := Ring.choose_smul_choose a (n := n+1) (k := n) (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel_left, Ring.choose_one_right] using h

theorem negative_half_choose (n : ℕ) :
    Ring.choose (-(1/2:ℝ)) n = (-1:ℝ)^n*bin n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    have hc := choose_step (-(1/2:ℝ)) n
    rw [ih] at hc
    have hb := bin_succ n
    rw [pow_succ]
    apply (mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity))
    nlinarith only [hc, congrArg (fun t : ℝ => (-1:ℝ)^n*t) hb]

theorem inverse_sqrt_hasSum (t : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ => bin n*t^n) (Real.sqrt (1-t))⁻¹ := by
  have hh := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1/2:ℝ))).hasSum_sub
    (y := -t) (by
      simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using ENNReal.ofReal_lt_one.mpr ht)
  simp only [binomialSeries, sub_zero, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at hh
  have hterm (n : ℕ) : Ring.choose (-(1/2:ℝ)) n*(-t)^n = bin n*t^n := by
    rw [negative_half_choose, neg_pow]
    have hsign : (-1:ℝ)^n*(-1)^n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc
      _ = ((-1:ℝ)^n*(-1)^n)*(bin n*t^n) := by ring
      _ = _ := by rw [hsign, one_mul]
  have he : (1+-t) ^ (-(1/2:ℝ)) = (Real.sqrt (1-t))⁻¹ := by
    rw [Real.rpow_neg (by linarith [(abs_lt.mp ht).2]), Real.sqrt_eq_rpow]
    congr 2
  rw [he] at hh
  exact hh.congr_fun (fun n => (hterm n).symm)

theorem even_sine_integral (n : ℕ) :
    (∫ ψ in (0:ℝ)..Real.pi/2, Real.sin ψ^(2*n)) = Real.pi/2*bin n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, integral_sin_pow]
    simp only [Real.sin_zero, zero_pow (by omega : 2*n+1 ≠ 0), Real.cos_zero,
      Real.sin_pi_div_two, one_pow, Real.cos_pi_div_two, zero_mul, mul_zero,
      sub_zero, zero_div, zero_add, ih]
    have hb := bin_succ n
    push_cast
    field_simp
    nlinarith only [hb]

theorem elliptic_integrand_hasSum (x ψ : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => bin n*x^(2*n)*Real.sin ψ^(2*n)) (delta x ψ)⁻¹ := by
  have hs : Real.sin ψ^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
  have hlt : |x^2*Real.sin ψ^2| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg x)).trans_lt
      (by simpa using (sq_lt_one_iff_abs_lt_one x).mpr hx)
  convert inverse_sqrt_hasSum (x^2*Real.sin ψ^2) hlt using 1
  · funext n
    rw [mul_pow, pow_mul, pow_mul]
    ring
  · rfl

theorem elliptic_return_series (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (bin n)^2*x^(2*n)) (M x) := by
  have hx2 : |x^2| < 1 := by
    simpa only [abs_of_nonneg (sq_nonneg x)] using (sq_lt_one_iff_abs_lt_one x).mpr hx
  have hgeo := summable_geometric_of_abs_lt_one hx2
  have hh := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := Real.pi/2)
    (F := fun n ψ => bin n*x^(2*n)*Real.sin ψ^(2*n))
    (f := fun ψ => (delta x ψ)⁻¹) (fun n _ => (x^2)^n)
    (fun n => (by fun_prop : Continuous (fun ψ : ℝ => bin n*x^(2*n)*Real.sin ψ^(2*n))).aestronglyMeasurable)
    (fun n => Eventually.of_forall (fun ψ _ => by
      have hsin : |Real.sin ψ|^(2*n) ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one ψ) (2*n)
      have hb := bin_le_one n
      have hn := bin_nonnegative n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn, abs_pow,
        abs_pow]
      rw [show |x|^(2*n) = (x^2)^n by rw [pow_mul, sq_abs]]
      calc
        _ ≤ bin n*(x^2)^n*1 := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ ≤ (x^2)^n := by nlinarith [pow_nonneg (sq_nonneg x) n]))
    (Eventually.of_forall (fun _ _ => hgeo)) intervalIntegrable_const
    (Eventually.of_forall (fun ψ _ => elliptic_integrand_hasSum x ψ hx))
  have he (n : ℕ) :
      (2/Real.pi)*(∫ ψ in (0:ℝ)..Real.pi/2,
        bin n*x^(2*n)*Real.sin ψ^(2*n)) = (bin n)^2*x^(2*n) := by
    rw [intervalIntegral.integral_const_mul, even_sine_integral]
    field_simp
  have hm := hh.mul_left (2/Real.pi)
  simp_rw [he] at hm
  exact hm

theorem return_term_even (x : ℝ) (n : ℕ) :
    (returnCount (2*n):ℝ)*(x/4)^(2*n) = (bin n)^2*x^(2*n) := by
  have heven : Even (2*n) := ⟨n, by omega⟩
  have hdiv : (2*n)/2 = n := by omega
  have hp (a : ℝ) : a^(2*n) = (a^n)^2 := by
    rw [← pow_mul]
    congr 1
    omega
  simp only [returnCount, ite_eq_left heven, hdiv, Nat.cast_pow, bin, hp, div_pow]
  ring

set_option maxHeartbeats 800000 in
theorem returns (x : ℝ) (hx : x ∈ band) :
    HasSum (fun d : ℕ => (returnCount d:ℝ)*(x/4)^d) (M x) := by
  have he : HasSum (fun n : ℕ => (returnCount (2*n):ℝ)*(x/4)^(2*n)) (M x) := by
    simpa only [return_term_even] using elliptic_return_series x (abs_lt.mpr hx)
  have hodd (n : ℕ) : ¬ Even (2*n+1) := by rintro ⟨k, hk⟩; omega
  have ho : HasSum (fun n : ℕ => (returnCount (2*n+1):ℝ)*(x/4)^(2*n+1)) 0 := by
    simp only [returnCount, ite_eq_right (hodd _), Nat.cast_zero, zero_mul]
    exact hasSum_zero
  simpa only [add_zero] using HasSum.even_add_odd
    (f := fun d : ℕ => (returnCount d:ℝ)*(x/4)^d) he ho

end HarperSquare.FoldProofs
