import HarperSquare.MainSteps.Catalan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem power_log_integrable (m : ℕ) :
    IntervalIntegrable (fun t : ℝ => t^m*Real.log t) volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)

theorem power_log_integral (m : ℕ) :
    (∫ t in (0:ℝ)..1, t^m*(-Real.log t)) = 1/(m+1:ℝ)^2 := by
  let A : ℝ → ℝ := fun t => t^(m+1)*Real.log t/(m+1)-t^(m+1)/(m+1:ℝ)^2
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (t^m*Real.log t) t := by
    intro t ht
    have hh := (((hasDerivAt_pow (m+1) t).mul (Real.hasDerivAt_log ht.1.ne')).div_const
      (m+1:ℝ)).sub ((hasDerivAt_pow (m+1) t).div_const ((m+1:ℝ)^2))
    convert hh using 1
    dsimp [A]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [ht.1.ne', hm]
    simp only [pow_succ]
    ring
  have ha : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hl := tendsto_log_mul_rpow_nhdsGT_zero
      (show (0:ℝ) < ((m+1:ℕ):ℝ) by positivity)
    simp only [Real.rpow_natCast] at hl
    have hp : Tendsto (fun t : ℝ => t^(m+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow (m+1)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [A, mul_comm, zero_div, sub_zero] using (hl.div_const (m+1:ℝ)).sub
      (hp.div_const ((m+1:ℝ)^2))
  have hb : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 (-1/(m+1:ℝ)^2)) := by
    have hc : ContinuousAt A 1 := by
      dsimp [A]
      fun_prop (disch := norm_num)
    simpa [A, div_eq_mul_inv] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0:ℝ) < 1) hd (power_log_integrable m) ha hb
  rw [show (fun t : ℝ => t^m*(-Real.log t)) = (fun t => -(t^m*Real.log t)) by
    funext t; ring, intervalIntegral.integral_neg, hi]
  ring

theorem catalan_log_integral :
    (∫ t in (0:ℝ)..1, (-Real.log t)/(1+t^2)) = catalan := by
  let F : ℕ → ℝ → ℝ := fun n t => (-1:ℝ)^n*t^(2*n)*(-Real.log t)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hint (n : ℕ) : Integrable (F n) μ := by
    have h := (power_log_integrable (2*n)).neg.const_mul ((-1:ℝ)^n)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
    exact h.congr (Eventually.of_forall (fun t => by dsimp [F]; ring))
  have hterm (n : ℕ) : (∫ t, F n t ∂μ) = (-1:ℝ)^n/(2*n+1:ℝ)^2 := by
    change (∫ t in Ioc (0:ℝ) 1, _) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simp only [F, mul_assoc]
    rw [intervalIntegral.integral_const_mul, power_log_integral]
    push_cast
    ring
  -- §3, main-results proof Step 3: integrate each finite geometric sum,
  -- then pass to the limit with the majorant -log t and partial sums in [0,1].
  have hlim := MainSteps.geometric_log_limit
  have he (n : ℕ) : (∫ t in (0:ℝ)..1,
      (∑ j ∈ Finset.range n, (-(t^2))^j)*(-Real.log t)) =
      ∑ j ∈ Finset.range n, (-1:ℝ)^j/(2*j+1:ℝ)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    change (∫ t, _ ∂μ) = _
    simp_rw [Finset.sum_mul]
    have hF (j : ℕ) (t : ℝ) : (-(t^2))^j*(-Real.log t) = F j t := by
      dsimp [F]
      rw [neg_pow,pow_mul]
    simp_rw [hF]
    rw [integral_finset_sum _ (fun j _ => hint j)]
    exact Finset.sum_congr rfl (fun j _ => hterm j)
  simp_rw [he] at hlim
  -- Identify the scalar series defining G. This scalar summability is
  -- not an interchange theorem; the integral limit above is dominated convergence.
  have habs : Summable (fun n : ℕ => ‖(-1:ℝ)^n/(2*n+1:ℝ)^2‖) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp only at h; omega)
    simpa only [norm_div,norm_pow,norm_neg,norm_one,one_pow,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (2*(_ : ℕ)+1:ℝ)),
      Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have hs : HasSum (fun j : ℕ => (-1:ℝ)^j/(2*j+1:ℝ)^2)
      (∫ t in (0:ℝ)..1, (-Real.log t)/(1+t^2)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm habs).mpr hlim
  exact hs.tsum_eq.symm

end HarperSquare.FoldProofs

