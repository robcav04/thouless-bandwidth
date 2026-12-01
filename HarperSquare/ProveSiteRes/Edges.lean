import HarperSquare.ProveSiteRes.Centre
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem site_density_measurable : Measurable squareSiteDensity := by
  have hK : Measurable K := by
    have h : StronglyMeasurable (fun p : ℝ × ℝ => (delta p.1 p.2)⁻¹) :=
      (by unfold delta; fun_prop : Measurable (fun p : ℝ × ℝ => (delta p.1 p.2)⁻¹)).stronglyMeasurable
    have hi := h.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) (Real.pi/2)))
    change Measurable (fun x : ℝ => ∫ ψ in (0:ℝ)..Real.pi/2, (delta x ψ)⁻¹)
    simpa only [intervalIntegral.integral_of_le Real.pi_div_two_pos.le] using hi.measurable
  unfold squareSiteDensity
  exact Measurable.ite (by measurability)
    ((hK.comp (by fun_prop)).div_const _) measurable_const

theorem site_density_nonnegative (t : ℝ) : 0 ≤ squareSiteDensity t := by
  unfold squareSiteDensity
  split_ifs
  · apply div_nonneg _ (by positivity)
    exact intervalIntegral.integral_nonneg Real.pi_div_two_pos.le
      (by intro ψ _; exact inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rfl

theorem site_density_integrable : Integrable squareSiteDensity := by
  haveI : IsProbabilityMeasure (densityMeasure squareSiteDensity) := by
    rw [← (show squareSiteLaw = densityMeasure squareSiteDensity from free_density_measure)]
    exact (show IsProbabilityMeasure squareSiteLaw from free_probability)
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (densityMeasure squareSiteDensity) := integrable_const _
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul'
    site_density_measurable.ennreal_ofReal (by simp)] at hi
  simpa only [ENNReal.toReal_ofReal (site_density_nonnegative _), smul_eq_mul, mul_one] using hi

def halfPoisson (a y x : ℝ) : ℝ := (2/Real.pi)*y/(y^2+(a-x)^2)

theorem halfPoisson_window (a y : ℝ) (hy : 0 < y) :
    (∫ x in Ioo (a-1) a, halfPoisson a y x) = (2/Real.pi)*Real.arctan (1/y) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : a-1 ≤ a)]
  unfold halfPoisson
  simp only [mul_div_assoc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => y/(y^2+x^2)) a]
  have hb : a-(a-1) = 1 := by ring
  rw [sub_self, hb, integral_div_sq_add_sq]
  simp

/-- A.1, after (A.1): the Poisson kernel puts half its mass on each side
of its centre. The local one-sided density limit and the integrable tail
give the vertical half-value at a jump. -/
theorem poisson_left_limit (h : ℝ → ℝ) (hh : Integrable h) (a A : ℝ)
    (hlim : Tendsto h (𝓝[<] a) (𝓝 A)) :
    Tendsto (fun y : ℝ => ∫ x in Iio a, halfPoisson a y x*h x)
      (𝓝[>] 0) (𝓝 A) := by
  have hnonneg : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ x ∈ Iio a, 0 ≤ halfPoisson a y x := by
    filter_upwards [self_mem_nhdsWithin] with y hy x _
    change 0 < y at hy
    unfold halfPoisson
    positivity
  have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (halfPoisson a y) (volume.restrict (Iio a)) := by
    filter_upwards with y
    exact (by unfold halfPoisson; fun_prop : Measurable (halfPoisson a y)).aestronglyMeasurable
  have hmass : Tendsto (fun y : ℝ => ∫ x in Ioo (a-1) a, halfPoisson a y x)
      (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      tendsto_inv_nhdsGT_zero
    have h' := h.const_mul (2/Real.pi)
    have he : (2/Real.pi)*(Real.pi/2) = 1 := by field_simp
    rw [he] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [one_div, Function.comp_def] using (halfPoisson_window a y hy).symm
  have huniform : ∀ u : Set ℝ, IsOpen u → a ∈ u →
      TendstoUniformlyOn (fun y x => halfPoisson a y x) 0 (𝓝[>] 0) (Iio a \ u) := by
    intro u hu hau
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hau)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hl : Tendsto (fun y : ℝ => (2/Real.pi)*y/δ^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_const.mul continuous_id).div_const (δ^2)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds hε)] with y hy hyε x hx
    change 0 < y at hy
    have hdist : δ ≤ |a-x| := by
      by_contra! h
      apply hx.2
      exact hsub (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using h)
    have hden : δ^2 ≤ y^2+(a-x)^2 := by
      nlinarith [sq_nonneg y, sq_nonneg (|a-x|-δ), sq_abs (a-x)]
    have hbound : halfPoisson a y x ≤ (2/Real.pi)*y/δ^2 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hn : 0 ≤ halfPoisson a y x := by unfold halfPoisson; positivity
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
      abs_of_nonneg hn]
    exact hbound.trans_lt hyε
  have hn : Ioo (a-1) a ∈ 𝓝[Iio a] a := Ioo_mem_nhdsLT (by linarith)
  have hp := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    measurableSet_Iio measurableSet_Ioo (fun _ hx => hx.2) hn
    (by exact ne_of_lt (measure_Ioo_lt_top : volume (Ioo (a-1) a) < ∞))
    hnonneg huniform hmass hmeas hh.integrableOn hlim
  simpa only [smul_eq_mul] using hp

theorem site_density_even (x : ℝ) : squareSiteDensity (-x) = squareSiteDensity x := by
  simp [squareSiteDensity, neg_div, neg_sq]

/-- The normalized negative imaginary part -Im G/π of the site Cauchy transform
is the Poisson integral of the site density, halfPoisson/2 being the normalized
Poisson kernel. This is the Stieltjes/Poisson readout used in A.1. -/
theorem green_im_poisson (s y : ℝ) (hy : 0 < y) :
    -(squareSiteGreen ((s:ℂ)+Complex.I*y)).im/Real.pi =
      (∫ x : ℝ, halfPoisson s y x*squareSiteDensity x)/2 := by
  haveI := (show IsProbabilityMeasure squareSiteLaw from free_probability)
  let F : ℝ → ℂ := fun x => (((s:ℂ)+Complex.I*y)-(x:ℂ))⁻¹
  have hF : Integrable F squareSiteLaw := by
    refine (integrable_const (y⁻¹)).mono' (by dsimp [F]; fun_prop) ?_
    filter_upwards with x
    have hn : y ≤ ‖((s:ℂ)+Complex.I*y)-(x:ℂ)‖ := by
      simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        add_zero, sub_zero] using Complex.im_le_norm (((s:ℂ)+Complex.I*y)-(x:ℂ))
    exact (norm_inv _).trans_le (inv_anti₀ hy hn)
  change -(∫ x, F x ∂squareSiteLaw).im/Real.pi = _
  have him : (∫ x, F x ∂squareSiteLaw).im = ∫ x, (F x).im ∂squareSiteLaw :=
    (integral_im hF).symm
  rw [him, ← integral_neg, ← integral_div]
  rw [(show squareSiteLaw = densityMeasure squareSiteDensity from free_density_measure), densityMeasure,
    integral_withDensity_eq_integral_toReal_smul site_density_measurable.ennreal_ofReal (by simp)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (site_density_nonnegative x)]
  simp only [F, smul_eq_mul, Complex.inv_im, Complex.sub_im, Complex.sub_re,
    Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
    Complex.normSq_apply, halfPoisson]
  ring

theorem upper_edge_poisson :
    Tendsto (fun y : ℝ => -(squareSiteGreen ((4:ℂ)+Complex.I*y)).im/Real.pi)
      (𝓝[>] 0) (𝓝 (1/(8*Real.pi))) := by
  have hd := density_interior_edge 4 (by norm_num)
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-4:ℝ)<4)] at hd
  have h := (poisson_left_limit squareSiteDensity site_density_integrable 4
    (1/(4*Real.pi)) hd).div_const 2
  have he : (1/(4*Real.pi))/2 = 1/(8*Real.pi) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hg := green_im_poisson 4 y hy
  norm_num only [Complex.ofReal_ofNat] at hg
  rw [hg]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hx4 : 4 ≤ x := le_of_not_gt hx
    have hxa : ¬ |x| < 4 := by nlinarith [le_abs_self x]
    simp only [squareSiteDensity, ite_eq_right hxa, mul_zero])

theorem vertical_edge_poisson (s : ℝ) (hs : s = -4 ∨ s = 4) :
    Tendsto (fun y : ℝ => -(squareSiteGreen ((s:ℂ)+Complex.I*y)).im/Real.pi)
      (𝓝[>] 0) (𝓝 (1/(8*Real.pi))) := by
  rcases hs with rfl | rfl
  · apply upper_edge_poisson.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hg := green_im_poisson 4 y hy
    norm_num only [Complex.ofReal_ofNat] at hg
    rw [green_im_poisson (-4) y hy, hg]
    congr 1
    rw [← integral_neg_eq_self (f := fun x : ℝ => halfPoisson (-4) y x*squareSiteDensity x)]
    apply integral_congr_ae
    filter_upwards with x
    rw [site_density_even]
    congr 1
    unfold halfPoisson
    congr 2
    ring
  · exact upper_edge_poisson

end HarperSquare.ProveSiteRes

