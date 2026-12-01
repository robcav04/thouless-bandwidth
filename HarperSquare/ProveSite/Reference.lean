import HarperSquare.Energy
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-! Corollary 3.5: identify the central Taylor coefficients with the
binomial return series from (2.3). No fold-moment representation is used. -/
noncomputable section
open scoped Topology ENNReal NNReal
open Filter MeasureTheory Set
namespace HarperSquare.ProveSite

theorem reference_power_series : HasFPowerSeriesAt M
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (returnCount n:ℝ)/4^n)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => (returnCount n:ℝ)/4^n)
  have hs := (reference_returns (1/2) (by constructor <;> norm_num)).summable.norm
  have hp : (1/2:ℝ≥0∞) ≤ p.radius := by
    rw [← show ((1/2:ℝ≥0):ℝ≥0∞) = (1/2:ℝ≥0∞) by norm_num]
    apply p.le_radius_of_summable (r := (1/2:ℝ≥0))
    convert hs using 1
    ext n
    simp [p, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, div_pow]
    ring
  have hf : HasFPowerSeriesOnBall M p 0 (1/2) := by
    refine ⟨hp, by norm_num, ?_⟩
    intro y hy
    have hy' : |y| < (1/2:ℝ) := by
      have hy₀ : ENNReal.ofReal |y| < ENNReal.ofReal (1/2:ℝ) := by
        simpa [Metric.mem_eball, edist_dist, Real.norm_eq_abs] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hy₀
    have hh := reference_returns y (abs_lt.mp (hy'.trans (by norm_num)))
    simp only [zero_add]
    convert hh using 1
    ext n
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_pow]
    ring
  exact hf.hasFPowerSeriesAt

theorem reference_taylor (d : ℕ) : taylor M d = (returnCount d:ℝ)/4^d := by
  have h := reference_power_series.eq_formalMultilinearSeries
    reference_power_series.analyticAt.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p d (fun _ => 1)) h
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one, one_mul, taylor, div_eq_mul_inv, mul_comm] using hc.symm

theorem reference_taylor_explicit (n : ℕ) :
    taylor M (2*n) = (Nat.choose (2*n) n:ℝ)^2/16^n ∧
      taylor M (2*n+1) = 0 ∧ taylor M 0 = 1 := by
  have he : Even (2*n) := ⟨n, by omega⟩
  have ho : ¬ Even (2*n+1) := by rintro ⟨k,hk⟩; omega
  have hd : (2*n)/2 = n := by omega
  simp only [reference_taylor, returnCount, ite_eq_left he, ite_eq_right ho, hd,
    Nat.cast_pow, Nat.cast_zero, zero_div]
  constructor
  · congr 1
    rw [pow_mul]
    norm_num
  · norm_num

theorem reference_lower_bound (x : ℝ) (hx : x ∈ band) : 1 ≤ M x := by
  have hx2 : x^2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  have hi := (elliptic_integrand_continuous x (abs_lt.mpr hx)).intervalIntegrable
    (μ := volume) 0 (Real.pi/2)
  have hbound (ψ : ℝ) : 1 ≤ (delta x ψ)⁻¹ := by
    have hs : Real.sin ψ^2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have hpos : 0 < 1-x^2*Real.sin ψ^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
    have hp : 0 < delta x ψ := Real.sqrt_pos.mpr hpos
    have hle : delta x ψ ≤ 1 := by
      apply Real.sqrt_le_one.mpr
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (Real.sin ψ))]
    exact (one_le_inv₀ hp).mpr hle
  have hint := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
    (intervalIntegrable_const (c := (1:ℝ))) hi (fun ψ _ => hbound ψ)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
  have hh := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 2/Real.pi)
  have he : (2/Real.pi)*(Real.pi/2) = 1 := by field_simp
  rw [he] at hh
  exact hh

theorem reference_log_lower_bound (x : ℝ) (hx : x ∈ band) :
    (2/Real.pi) * (Real.log (Real.pi/2) - Real.log (Real.sqrt (1-x^2))) ≤ M x := by
  let a := Real.sqrt (1-x^2)
  let L := Real.pi/2
  have hx2 : x^2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a^2 = 1-x^2 := Real.sq_sqrt (by linarith)
  have hL : 0 < L := Real.pi_div_two_pos
  have hden : ∀ ψ ∈ Icc 0 L, 0 < a+L-ψ := by intro ψ hψ; linarith [hψ.2]
  have hc : ContinuousOn (fun ψ => (a+L-ψ)⁻¹) (Icc 0 L) :=
    ContinuousOn.inv₀ (by fun_prop) (fun ψ hψ => (hden ψ hψ).ne')
  have hi := (elliptic_integrand_continuous x (abs_lt.mpr hx)).intervalIntegrable
    (μ := volume) 0 L
  have hbound (ψ : ℝ) (hψ : ψ ∈ Icc 0 L) : (a+L-ψ)⁻¹ ≤ (delta x ψ)⁻¹ := by
    have ht : 0 ≤ L-ψ := by linarith [hψ.2]
    have hcos : Real.cos ψ ≤ L-ψ := by
      simpa only [L, Real.sin_pi_div_two_sub] using Real.sin_le ht
    have hcos0 : 0 ≤ Real.cos ψ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
    have hcos2 : Real.cos ψ^2 ≤ (L-ψ)^2 := by nlinarith
    have hcs : x^2*Real.cos ψ^2 ≤ Real.cos ψ^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hx2.le (sq_nonneg (Real.cos ψ))]
    have hs : 0 < 1-x^2*Real.sin ψ^2 := by
      have hb : Real.sin ψ^2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
    have hd : delta x ψ ≤ a+L-ψ := by
      have hsq := Real.sq_sqrt hs.le
      change (Real.sqrt (1-x^2*Real.sin ψ^2)) ≤ _
      nlinarith [Real.sqrt_nonneg (1-x^2*Real.sin ψ^2),
        mul_nonneg ha.le ht,
        congrArg (fun r : ℝ => x^2*r) (Real.sin_sq_add_cos_sq ψ)]
    exact (inv_le_inv₀ (hden ψ hψ) (Real.sqrt_pos.mpr hs)).mpr hd
  have hb := intervalIntegral.integral_mono_on hL.le
    (hc.intervalIntegrable_of_Icc hL.le) hi hbound
  have hint : (∫ ψ in (0:ℝ)..L, (a+L-ψ)⁻¹) = Real.log (a+L)-Real.log a := by
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, sub_zero,
      integral_inv_of_pos ha (by linarith), Real.log_div (by linarith) ha.ne']
  rw [hint] at hb
  have hlog : Real.log L ≤ Real.log (a+L) :=
    Real.log_le_log hL (by linarith)
  have hh := mul_le_mul_of_nonneg_left
    (show Real.log L-Real.log a ≤ ∫ ψ in (0:ℝ)..L, (delta x ψ)⁻¹ by linarith)
    (by positivity : 0 ≤ 2/Real.pi)
  exact hh

theorem reference_tip_divergence (e : ℝ) (he : |e| = 1) :
    Tendsto M (𝓝[band] e) atTop := by
  have he2 : e^2 = 1 := by nlinarith [sq_abs e]
  have ha0 : Tendsto (fun x : ℝ => Real.sqrt (1-x^2)) (𝓝[band] e) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.sqrt (1-x^2)) (𝓝 e) (𝓝 (Real.sqrt (1-e^2))) :=
      (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_id.pow 2))).tendsto
    simpa only [he2, sub_self, Real.sqrt_zero] using
      h.mono_left (nhdsWithin_le_nhds (s := band))
  have ha : Tendsto (fun x : ℝ => Real.sqrt (1-x^2)) (𝓝[band] e) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ha0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply Real.sqrt_pos.mpr
    have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
    linarith
  have hlog := Real.tendsto_log_nhdsGT_zero.comp ha
  apply tendsto_atTop.mpr
  intro b
  have ht := hlog.eventually (eventually_le_atBot (Real.log (Real.pi/2)-b*Real.pi/2))
  filter_upwards [ht, self_mem_nhdsWithin] with x hlog hx
  have hb := reference_log_lower_bound x hx
  have hp : 0 < 2/Real.pi := by positivity
  change Real.log (Real.sqrt (1-x^2)) ≤ Real.log (Real.pi/2)-b*Real.pi/2 at hlog
  have heq : (2/Real.pi)*(b*Real.pi/2) = b := by field_simp
  apply le_trans _ hb
  rw [← heq]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith

theorem reference_basic_facts :
    M 0 = 1 ∧ (∀ x ∈ band, 1 ≤ M x) ∧
    Tendsto M (𝓝[<] (1:ℝ)) atTop ∧ Tendsto M (𝓝[>] (-1:ℝ)) atTop ∧
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[>] (-1:ℝ)) (𝓝 0) := by
  refine ⟨FoldProofs.reference_at_zero, reference_lower_bound, ?_, ?_,
    FoldProofs.reference_endpoint_heights.1, FoldProofs.reference_endpoint_heights.2⟩
  · simpa only [band, nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ)<1)] using
      reference_tip_divergence 1 (by norm_num)
  · simpa only [band, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ)<1)] using
      reference_tip_divergence (-1) (by norm_num)

end HarperSquare.ProveSite
