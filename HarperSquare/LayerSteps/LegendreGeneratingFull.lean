import HarperSquare.LayerSteps.LaplaceGenerating
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Proposition 8.2, Step 2, for every |a| ≤ 1. The angular geometric
sum and evaluated integral are the existing printed generating display.
The lemmas below identify its coefficients with the package's polynomial
convention. Only the scalar generating function is differentiated; no
recurrence for angular integrals or integration by parts is used. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.LayerSteps

def legendreKernel (a t : ℝ) : ℝ := (Real.sqrt (1-2*a*t+t^2))⁻¹

lemma legendreKernel_analytic (a : ℝ) : AnalyticAt ℝ (legendreKernel a) 0 := by
  have hs : HasFPowerSeriesAt (fun s : ℝ => (Real.sqrt (1-s))⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ bin) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with s hs
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using
      FoldProofs.inverse_sqrt_hasSum s (by simpa [Real.dist_eq] using hs)
  have hp : AnalyticAt ℝ (fun t : ℝ => 2*a*t-t^2) 0 := by fun_prop
  convert hs.analyticAt.comp_of_eq hp (by norm_num) using 1
  ext t
  simp only [Function.comp_apply, legendreKernel]
  congr 2
  ring

lemma taylor_add_real (f g : ℝ → ℝ) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    taylor (fun x => f x+g x) n = taylor f n+taylor g n := by
  simp only [taylor, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, smul_add]

lemma taylor_sub_real (f g : ℝ → ℝ) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    taylor (fun x => f x-g x) n = taylor f n-taylor g n := by
  simp only [taylor, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]

lemma taylor_const_mul_real (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    taylor (fun x => c*f x) n = c*taylor f n := by
  simp only [taylor, iteratedDeriv_const_mul_field, smul_eq_mul]
  ring

lemma taylor_deriv_real (f : ℝ → ℝ) (n : ℕ) :
    taylor (deriv f) n = (n+1)*taylor f (n+1) := by
  simp only [taylor, ← iteratedDeriv_succ', smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma taylor_X_mul (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    taylor (fun x => x*f x) (n+1) = taylor f n := by
  have hd := iteratedDeriv_fun_mul (f := fun x : ℝ => x) (g := f)
    (n := n+1) (x := 0) analyticAt_id.contDiffAt hf.contDiffAt
  have he : (∑ i ∈ Finset.range (n+1+1), ((n+1).choose i:ℝ)*
      iteratedDeriv i (fun x : ℝ => x) 0*iteratedDeriv (n+1-i) f 0) =
      (n+1)*iteratedDeriv n f 0 := by
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i hi hi1
      simp [iteratedDeriv_fun_id_zero, hi1]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  rw [he] at hd
  simp only [taylor, hd, smul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hfac : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Identify the Legendre polynomial convention by the coefficients of
the inverse square root in the printed generating display. Its scalar
differential identity gives exactly the defining polynomial recursion. -/
lemma legendreKernel_coefficients (a : ℝ) (n : ℕ) :
    taylor (legendreKernel a) n = LegendreValue n a := by
  let G := legendreKernel a
  have hG : AnalyticAt ℝ G 0 := legendreKernel_analytic a
  have hD : AnalyticAt ℝ (deriv G) 0 := hG.deriv
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1-2*a*t+t^2 := by
    have hc : ContinuousAt (fun t : ℝ => 1-2*a*t+t^2) 0 := by fun_prop
    have hz : (0:ℝ) < 1-2*a*0+0^2 := by norm_num
    exact hc.eventually (lt_mem_nhds hz)
  have hode : deriv G =ᶠ[𝓝 0] (fun t =>
      (2*a)*(t*deriv G t)-t*(t*deriv G t)+a*G t-t*G t) := by
    filter_upwards [hpos] with t ht
    have hs : Real.sqrt (1-2*a*t+t^2) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hp : HasDerivAt (fun t : ℝ => 1-2*a*t+t^2) (-2*a+2*t) t := by
      convert! ((hasDerivAt_const t (1:ℝ)).sub
        ((hasDerivAt_id t).const_mul (2*a))).add ((hasDerivAt_id t).pow 2) using 1 <;>
          simp only [id_eq] <;> ring
    have hd := (hp.sqrt ht.ne').inv hs
    change HasDerivAt G _ t at hd
    have he : (1-2*a*t+t^2)*deriv G t = (a-t)*G t := by
      rw [hd.deriv]
      dsimp [G, legendreKernel]
      field_simp [hs]
      rw [Real.sq_sqrt ht.le]
      ring
    linear_combination he
  have h0 : taylor G 0 = 1 := by simp [taylor, G, legendreKernel]
  have h1 : taylor G 1 = a := by
    have he := hode.eq_of_nhds
    have hv : G 0 = 1 := by simp [G, legendreKernel]
    simpa [taylor, iteratedDeriv_succ, hv] using he
  have hrec (k : ℕ) :
      (k+2)*taylor G (k+2) =
      (2*k+3)*a*taylor G (k+1)-(k+1)*taylor G k := by
    have he := hode.iteratedDeriv_eq (k+1)
    have he' : taylor (deriv G) (k+1) = taylor (fun t =>
        (2*a)*(t*deriv G t)-t*(t*deriv G t)+a*G t-t*G t) (k+1) := by
      simp only [taylor, he]
    have hXD : AnalyticAt ℝ (fun t => t*deriv G t) 0 := analyticAt_id.mul hD
    have hXXD : AnalyticAt ℝ (fun t => t*(t*deriv G t)) 0 := analyticAt_id.mul hXD
    have hXG : AnalyticAt ℝ (fun t => t*G t) 0 := analyticAt_id.mul hG
    have hA : AnalyticAt ℝ (fun t => (2*a)*(t*deriv G t)) 0 := analyticAt_const.mul hXD
    have hAG : AnalyticAt ℝ (fun t => a*G t) 0 := analyticAt_const.mul hG
    have hXX : taylor (fun t => t*(t*deriv G t)) (k+1) = k*taylor G k := by
      rw [taylor_X_mul _ hXD]
      cases k with
      | zero => simp [taylor]
      | succ k => rw [taylor_X_mul _ hD, taylor_deriv_real]; push_cast; ring
    rw [taylor_sub_real (fun t => (2*a)*(t*deriv G t)-t*(t*deriv G t)+a*G t)
        (fun t => t*G t) ((hA.sub hXXD).add hAG) hXG,
      taylor_add_real (fun t => (2*a)*(t*deriv G t)-t*(t*deriv G t))
        (fun t => a*G t) (hA.sub hXXD) hAG,
      taylor_sub_real (fun t => (2*a)*(t*deriv G t)) (fun t => t*(t*deriv G t)) hA hXXD,
      taylor_const_mul_real, taylor_const_mul_real, taylor_X_mul _ hD,
      taylor_X_mul _ hG, hXX, taylor_deriv_real, taylor_deriv_real] at he'
    push_cast at he' ⊢
    linear_combination he'
  change taylor G n = _
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k ih0 ih1 =>
    rw [LegendreValue]
    have hr := hrec k
    rw [ih0, ih1] at hr
    push_cast at hr ⊢
    have hk : (k:ℝ)+2 ≠ 0 := by positivity
    field_simp
    linear_combination hr

/-- Proposition 8.2's generating sum, with the polynomial parameter
unrestricted. This is coefficient identification, not an angular recurrence. -/
theorem legendre_generating_full (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, HasSum
      (fun n => (LegendreValue n a:ℂ)*(t:ℂ)^n) ((legendreKernel a t:ℝ):ℂ) := by
  have hh := hasFPowerSeriesAt_iff.mp (legendreKernel_analytic a).hasFPowerSeriesAt
  filter_upwards [hh] with t ht
  have ht' := Complex.ofRealCLM.hasSum ht
  simpa [FormalMultilinearSeries.coeff_ofScalars, ← legendreKernel_coefficients,
    taylor, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht'

/-- Laplace's formula by the printed geometric sum, generating-integral
evaluation and uniqueness of coefficients, now on the entire printed domain. -/
theorem laplace_generating_full (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
    angularPower a n = (LegendreValue n a:ℂ) := by
  have he := coefficients_unique (angularPower a) (fun n => (LegendreValue n a:ℂ))
    (fun t => ((legendreKernel a t:ℝ):ℂ))
    (by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/4)] with t ht
      have ht' : |t|<1/4 := by simpa [Real.dist_eq] using ht
      rw [show ((legendreKernel a t:ℝ):ℂ) = generatingIntegral a t by
        exact (generatingIntegral_value a t ha ht').symm]
      exact angular_generating_sum a t ha ht')
    (legendre_generating_full a)
  exact congrFun he n

end HarperSquare.LayerSteps
