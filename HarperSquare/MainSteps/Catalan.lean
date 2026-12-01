import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.MainSteps

/-- §3, main-results proof Step 3: finite geometric sums stay in [0,1]. -/
lemma geometric_partial_bounds (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, (-u)^j ∧
      (∑ j ∈ Finset.range n, (-u)^j) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ]
    constructor
    · nlinarith [mul_le_mul hu1 ih.2 ih.1 (by norm_num : (0:ℝ) ≤ 1)]
    · nlinarith [mul_nonneg hu ih.1]

/-- §3, Step 3: dominated convergence of finite sums with majorant −log v.
No summability of the integrals of absolute values is used. -/
lemma geometric_log_limit :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..1,
      (∑ j ∈ Finset.range n, (-(t^2))^j)*(-Real.log t)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, (-Real.log t)/(1+t^2))) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hlog : Integrable (fun t : ℝ => -Real.log t) μ := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      intervalIntegral.intervalIntegrable_log'.neg
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1 := by
    exact (ae_restrict_mem measurableSet_Ioc).and
      (ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 1 from by
        rw [ae_iff]; simpa using (measure_singleton (1:ℝ) : volume {(1:ℝ)} = 0)))
      |>.mono (fun t ht => ⟨ht.1.1, lt_of_le_of_ne ht.1.2 ht.2⟩)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => (∑ j ∈ Finset.range n, (-(t^2))^j)*(-Real.log t))
    (f := fun t => (-Real.log t)/(1+t^2)) (fun t => -Real.log t)
    (fun n => by fun_prop) hlog (fun n => ?_) ?_
  · simpa only [μ, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using h
  · filter_upwards [hmem] with t ht
    have hs := geometric_partial_bounds (t^2) (sq_nonneg t) (by nlinarith [ht.1, ht.2]) n
    have hl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hl)]
    exact mul_le_of_le_one_left hl hs.2
  · filter_upwards [hmem] with t ht
    have hlt : |-(t^2)| < 1 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg t)]
      nlinarith [ht.1, ht.2]
    have hs := (hasSum_geometric_of_abs_lt_one hlt).tendsto_sum_nat.mul_const (-Real.log t)
    simpa only [sub_neg_eq_add, div_eq_mul_inv, mul_comm] using hs

end HarperSquare.MainSteps

