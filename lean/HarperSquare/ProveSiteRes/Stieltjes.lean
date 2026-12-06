import HarperSquare.ProveSiteRes.FreeAtoms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def realPoisson (y t s : ℝ) : ℝ := y/(y^2+(t-s)^2)/Real.pi

theorem realPoisson_nonnegative (y t s : ℝ) (hy : 0 < y) : 0 ≤ realPoisson y t s := by
  unfold realPoisson
  positivity

theorem realPoisson_bound (y t s : ℝ) (hy : 0 < y) :
    ‖realPoisson y t s‖ ≤ y⁻¹/Real.pi := by
  rw [Real.norm_eq_abs,abs_of_nonneg (realPoisson_nonnegative y t s hy)]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have hd : 0 < y^2+(t-s)^2 := by positivity
  apply (div_le_iff₀ hd).mpr
  have he : y⁻¹*(y^2+(t-s)^2) = y+y⁻¹*(t-s)^2 := by field_simp
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hy.le) (sq_nonneg _))

theorem realPoisson_window (y a b s : ℝ) :
    (∫ t in a..b, realPoisson y t s) =
      (Real.arctan ((b-s)/y)-Real.arctan ((a-s)/y))/Real.pi := by
  unfold realPoisson
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => y/(y^2+t^2)) s,
    integral_div_sq_add_sq]

theorem realPoisson_window_bound (y a b s : ℝ) (hy : 0 < y) (hab : a ≤ b) :
    ‖∫ t in a..b, realPoisson y t s‖ ≤ 1 := by
  have hn : 0 ≤ ∫ t in a..b, realPoisson y t s :=
    intervalIntegral.integral_nonneg_of_forall hab (fun t => realPoisson_nonnegative y t s hy)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,realPoisson_window]
  apply (div_le_one Real.pi_pos).mpr
  linarith [Real.arctan_lt_pi_div_two ((b-s)/y),Real.neg_pi_div_two_lt_arctan ((a-s)/y)]

theorem arctan_scaled_upper_limit (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun y : ℝ => Real.arctan (u/y)) (𝓝[>] (0:ℝ))
      (𝓝 (if 0 < u then Real.pi/2 else -(Real.pi/2))) := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have hh := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith : 0 < -u))).neg
    rw [if_neg (not_lt.mpr hn.le)]
    apply hh.congr'
    filter_upwards with y
    simp only [Function.comp_def]
    rw [← Real.arctan_neg]
    congr 1
    field_simp
  · rw [if_pos hp]
    have hh := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hp)
    simpa only [div_eq_mul_inv,Function.comp_def] using hh

theorem realPoisson_window_limit (a b s : ℝ) (hab : a < b) (ha : s ≠ a) (hb : s ≠ b) :
    Tendsto (fun y : ℝ => ∫ t in a..b, realPoisson y t s) (𝓝[>] (0:ℝ))
      (𝓝 ((Ioo a b).indicator (fun _ => (1:ℝ)) s)) := by
  have h := ((arctan_scaled_upper_limit (b-s) (sub_ne_zero.mpr hb.symm)).sub
    (arctan_scaled_upper_limit (a-s) (sub_ne_zero.mpr ha.symm))).div_const Real.pi
  simp only [← realPoisson_window] at h
  have he : ((if 0 < b-s then Real.pi/2 else -(Real.pi/2))-
      (if 0 < a-s then Real.pi/2 else -(Real.pi/2)))/Real.pi =
      (Ioo a b).indicator (fun _ => (1:ℝ)) s := by
    rcases lt_or_gt_of_ne ha with hleft | hright
    · have hbs : s < b := hleft.trans hab
      simp [sub_pos.mpr hbs,sub_pos.mpr hleft,indicator_of_notMem
        (show s ∉ Ioo a b from fun hs => (not_lt.mpr hleft.le) hs.1)]
    · rcases lt_or_gt_of_ne hb with hinside | houtside
      · rw [if_pos (sub_pos.mpr hinside),if_neg (by linarith : ¬0<a-s),
          indicator_of_mem (show s ∈ Ioo a b from ⟨hright,hinside⟩)]
        field_simp
        <;> ring
      · rw [if_neg (by linarith : ¬0<b-s),if_neg (by linarith : ¬0<a-s),
          indicator_of_notMem (show s ∉ Ioo a b from fun hs => (not_lt.mpr houtside.le) hs.2)]
        simp
  rw [he] at h
  exact h

/-- The scalar Stieltjes inversion step used in A.1: integrate the
Poisson readout over an interval, use Fubini, and let its arctangent window
converge to the interval indicator. -/
theorem stieltjes_window_limit (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun y : ℝ => ∫ s : ℝ, (∫ t in a..b, realPoisson y t s) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 ((μ (Ioo a b)).toReal)) := by
  have hm : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (fun s : ℝ => ∫ t in a..b, realPoisson y t s) μ := by
    apply Eventually.of_forall
    intro y
    simp only [realPoisson_window]
    fun_prop
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ s ∂μ,
      ‖∫ t in a..b, realPoisson y t s‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Eventually.of_forall (fun s => realPoisson_window_bound y a b s hy hab.le)
  have hna : ∀ᵐ s : ℝ ∂μ, s ≠ a := by rw [ae_iff]; simpa using ha
  have hnb : ∀ᵐ s : ℝ ∂μ, s ≠ b := by rw [ae_iff]; simpa using hb
  have hp : ∀ᵐ s ∂μ, Tendsto (fun y : ℝ => ∫ t in a..b, realPoisson y t s)
      (𝓝[>] (0:ℝ)) (𝓝 ((Ioo a b).indicator (fun _ => (1:ℝ)) s)) := by
    filter_upwards [hna,hnb] with s hs ht
    exact realPoisson_window_limit a b s hab hs ht
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun _ : ℝ => (1:ℝ)) hm hbound (integrable_const _) hp
  simpa only [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
    mul_one,measureReal_def] using hh

theorem poisson_interchange (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y a b : ℝ) (hy : 0 < y) (hab : a ≤ b) :
    (∫ t in a..b, (∫ s : ℝ, realPoisson y t s ∂μ)) =
      ∫ s : ℝ, (∫ t in a..b, realPoisson y t s) ∂μ := by
  let ν := volume.restrict (Ioc a b)
  let F : ℝ × ℝ → ℝ := fun p => realPoisson y p.1 p.2
  have hi : Integrable F (ν.prod μ) := by
    refine (integrable_const (y⁻¹/Real.pi)).mono'
      (show Measurable F from by dsimp [F,realPoisson]; fun_prop).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p => realPoisson_bound y p.1 p.2 hy)
  rw [intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hab]
  exact (integral_integral_swap hi)

theorem finite_cauchy_poisson (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t y : ℝ) (hy : 0 < y) :
    (∫ s : ℝ, realPoisson y t s ∂μ) =
      -(∫ s : ℝ, (((t:ℂ)+Complex.I*y)-(s:ℂ))⁻¹ ∂μ).im/Real.pi := by
  let F : ℝ → ℂ := fun s => (((t:ℂ)+Complex.I*y)-(s:ℂ))⁻¹
  have hi : Integrable F μ := by
    refine (integrable_const y⁻¹).mono' (by dsimp [F]; fun_prop) ?_
    apply Eventually.of_forall
    intro s
    simpa only [F,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero] using
      inverse_real_norm_bound ((t:ℂ)+Complex.I*y) (by simpa using hy) s
  have he : (∫ s : ℝ, F s ∂μ).im = ∫ s : ℝ, (F s).im ∂μ := (integral_im hi).symm
  rw [he,← integral_neg,← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  dsimp [F,realPoisson]
  simp only [Complex.inv_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    one_mul,zero_add,add_zero,sub_zero,Complex.normSq_apply,Complex.sub_re,
    Complex.add_re,Complex.mul_re,zero_mul]
  ring

/-- A.1's Stieltjes inversion on an interval where the boundary values
have a common integrable bound. The finite exceptional levels are handled
by exhausting the regular intervals. -/
theorem stieltjes_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b B : ℝ) (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0)
    (h : ℝ → ℝ)
    (hlim : ∀ t ∈ Ioc a b, Tendsto (fun y : ℝ => ∫ s : ℝ, realPoisson y t s ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (h t)))
    (hbound : ∀ y : ℝ, 0 < y → ∀ t ∈ Ioc a b,
      ‖∫ s : ℝ, realPoisson y t s ∂μ‖ ≤ B) :
    (μ (Ioo a b)).toReal = ∫ t in a..b, h t := by
  let ν := volume.restrict (Ioc a b)
  have hm : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (fun t : ℝ => ∫ s : ℝ, realPoisson y t s ∂μ) ν := by
    apply Eventually.of_forall
    intro y
    have hh : StronglyMeasurable (fun p : ℝ × ℝ => realPoisson y p.1 p.2) := by
      apply Measurable.stronglyMeasurable
      unfold realPoisson
      fun_prop
    exact hh.integral_prod_right'.aestronglyMeasurable
  have hbd : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ t ∂ν,
      ‖∫ s : ℝ, realPoisson y t s ∂μ‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun t ht => hbound y hy t ht)
  have hp : ∀ᵐ t ∂ν, Tendsto (fun y : ℝ => ∫ s : ℝ, realPoisson y t s ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (h t)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun t ht => hlim t ht)
  have hl := tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (fun _ : ℝ => B) hm hbd (integrable_const _) hp
  have he : (fun y : ℝ => ∫ t : ℝ, (∫ s : ℝ, realPoisson y t s ∂μ) ∂ν) =ᶠ[𝓝[>] (0:ℝ)]
      (fun y : ℝ => ∫ s : ℝ, (∫ t in a..b, realPoisson y t s) ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    change (∫ t in Ioc a b, (∫ s : ℝ, realPoisson y t s ∂μ)) = _
    rw [← intervalIntegral.integral_of_le hab.le]
    exact poisson_interchange μ y a b hy hab.le
  have hh := tendsto_nhds_unique (stieltjes_window_limit μ a b hab ha hb) (hl.congr' he)
  rw [intervalIntegral.integral_of_le hab.le]
  exact hh

end HarperSquare.ProveSiteRes
