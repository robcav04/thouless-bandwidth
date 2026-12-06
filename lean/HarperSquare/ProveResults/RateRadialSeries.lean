import HarperSquare.ProveResults.RateTaylor
import HarperSquare.ProveResults.SamplingSufficiency
import Mathlib.Analysis.Complex.Poisson

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate NNReal ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma fourier_nat_power (n : ℕ) (k : Circle) :
    (fourier 1 k)^n = fourier (n:ℤ) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← fourier_add]
    congr 1

lemma fourier_point_norm (n : ℤ) (k : Circle) : ‖fourier n k‖ = 1 := by
  simp only [fourier_apply, Circle.norm_coe]

def radialMap (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) : C(Circle,ℂ) :=
  ⟨fun k => F ((a:ℂ)*fourier 1 k), by
    apply continuous_iff_continuousAt.mpr
    intro k
    have hm : (a:ℂ)*fourier 1 k ∈ Metric.ball (0:ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ha.1, fourier_point_norm, mul_one] using ha.2
    exact (hF _ hm).continuousAt.comp (f := fun k : Circle => (a:ℂ)*fourier 1 k)
      (continuous_const.mul (fourier 1).continuous).continuousAt⟩

def radialPartial (F : ℂ → ℂ) (a : ℝ) (N : ℕ) : C(Circle,ℂ) :=
  ∑ n ∈ Finset.range N, (diskCoefficient F n*(a:ℂ)^n) • fourier (n:ℤ)

/-- Step 3: the analytic Taylor expansion converges uniformly on each
fixed radial circle strictly inside the level disk. -/
lemma radialPartial_tendsto (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (a : ℝ) (ha : 0 ≤ a ∧ a < 1) :
    Tendsto (radialPartial F a) atTop (𝓝 (radialMap F hF a ha)) := by
  let b : ℝ≥0 := ⟨(1+a)/2, by linarith [ha.1]⟩
  have hb : 0 < (b:ℝ) := by change 0 < (1+a)/2; linarith [ha.1]
  have hb1 : (b:ℝ) < 1 := by change (1+a)/2 < 1; linarith [ha.2]
  have hab : a < (b:ℝ) := by change a < (1+a)/2; linarith [ha.2]
  have hp := (hF.differentiableOn.mono
    (Metric.closedBall_subset_ball hb1)).hasFPowerSeriesOnBall hb
  let c : ℝ≥0 := ⟨(a+b)/2, by linarith [ha.1, b.2]⟩
  have hac : a < (c:ℝ) := by change a < (a+(b:ℝ))/2; linarith
  have hcb : (c:ℝ≥0∞) < (b:ℝ≥0∞) := by
    exact_mod_cast (show (c:ℝ) < (b:ℝ) by change (a+(b:ℝ))/2 < (b:ℝ); linarith)
  have hu := hp.tendstoUniformlyOn hcb
  have hdiag (n : ℕ) (z : ℂ) :
      cauchyPowerSeries F 0 b n (fun _ => z) = diskCoefficient F n*z^n := by
    have hh := hp.factorial_smul z n
    simp only [nsmul_eq_mul, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Finset.prod_const, Finset.card_fin, smul_eq_mul] at hh
    unfold diskCoefficient
    field_simp [show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero]
    linear_combination hh
  have huc : TendstoUniformly
      (fun (N : ℕ) (k : Circle) => radialPartial F a N k) (radialMap F hF a ha) atTop := by
    have hh := hu.comp (fun k : Circle => (a:ℂ)*fourier 1 k)
    have he : (fun k : Circle => (a:ℂ)*fourier 1 k) ⁻¹' Metric.ball 0 (c:ℝ) = univ := by
      ext k
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1, fourier_point_norm,
        mul_one, mem_univ, iff_true]
      exact hac
    rw [he] at hh
    apply tendstoUniformlyOn_univ.mp
    convert hh using 1
    · funext N k
      simp only [Function.comp_def, radialPartial, ContinuousMap.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, FormalMultilinearSeries.partialSum, hdiag,
        mul_pow, fourier_nat_power]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    · funext k
      change F ((a:ℂ)*fourier 1 k) = F (0+(a:ℂ)*fourier 1 k)
      rw [zero_add]
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    (fun K _ => huc.tendstoUniformlyOn)

lemma radial_character_integral (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (a : ℝ) (ha : 0 ≤ a ∧ a < 1)
    (m : ℤ) :
    (∫ k : Circle, radialMap F hF a ha k*fourier m k ∂AddCircle.haarAddCircle) =
      if m ≤ 0 then diskCoefficient F m.natAbs*(a:ℂ)^m.natAbs else 0 := by
  have hc := (radialPartial_tendsto F hF a ha).mul_const (fourier m)
  have hi := (circleIntegral AddCircle.haarAddCircle).continuous.continuousAt.tendsto.comp hc
  have hin (n : ℕ) : Integrable (fun k : Circle =>
      diskCoefficient F n*(a:ℂ)^n*fourier (n:ℤ) k*fourier m k) AddCircle.haarAddCircle := by
    have hh := circle_integrable AddCircle.haarAddCircle
      ((diskCoefficient F n*(a:ℂ)^n) • fourier (n:ℤ) * fourier m)
    change Integrable (fun k : Circle =>
      diskCoefficient F n*(a:ℂ)^n*fourier (n:ℤ) k*fourier m k) AddCircle.haarAddCircle at hh
    exact hh
  have hev : (fun N : ℕ =>
      ∫ k : Circle, radialPartial F a N k*fourier m k ∂AddCircle.haarAddCircle) =ᶠ[atTop]
        (fun _ => if m ≤ 0 then diskCoefficient F m.natAbs*(a:ℂ)^m.natAbs else 0) := by
    filter_upwards [eventually_gt_atTop m.natAbs] with N hN
    simp only [radialPartial, ContinuousMap.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [integral_finsetSum (f := fun n (k : Circle) =>
      diskCoefficient F n*(a:ℂ)^n*fourier (n:ℤ) k*fourier m k) _
      (fun n _ => hin n)]
    simp_rw [mul_assoc, ← fourier_add, integral_const_mul, haar_fourier]
    split_ifs with hm
    · rw [Finset.sum_eq_single m.natAbs]
      · simp only [Int.natCast_natAbs, abs_of_nonpos hm, neg_add_cancel,
          ite_true, mul_one]
      · intro n hn hne
        have hnm : (n:ℤ)+m ≠ 0 := by
          intro he
          have hh : (n:ℤ) = -m := by omega
          have hn' : n = m.natAbs := by omega
          exact hne hn'
        simp only [hnm, ite_false, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hN)).elim
    · apply Finset.sum_eq_zero
      intro n hn
      simp only [show (n:ℤ)+m ≠ 0 by omega, ite_false, mul_zero]
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr' hev.symm)

end HarperSquare.ProveResults


