import HarperSquare.ProveSiteRes.Stieltjes
import HarperSquare.FoldProofs.ReferenceContinuity

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def freeDensity (t : ℝ) : ℝ :=
  if |t| < 4 then K (Real.sqrt (1-(t/4)^2))/(2*Real.pi^2) else 0

theorem free_density_nonnegative (t : ℝ) : 0 ≤ freeDensity t := by
  unfold freeDensity
  split_ifs
  · apply div_nonneg _ (by positivity)
    exact intervalIntegral.integral_nonneg Real.pi_div_two_pos.le
      (fun φ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rfl

theorem free_density_measurable : Measurable freeDensity := by
  have hK : Measurable K := by
    have hh : StronglyMeasurable (fun p : ℝ × ℝ => (delta p.1 p.2)⁻¹) :=
      (by unfold delta; fun_prop : Measurable (fun p : ℝ × ℝ => (delta p.1 p.2)⁻¹)).stronglyMeasurable
    have hi := hh.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) (Real.pi/2)))
    change Measurable (fun x : ℝ => ∫ φ in (0:ℝ)..Real.pi/2, (delta x φ)⁻¹)
    simpa only [intervalIntegral.integral_of_le Real.pi_div_two_pos.le] using hi.measurable
  unfold freeDensity
  exact Measurable.ite (by measurability) ((hK.comp (by fun_prop)).div_const _) measurable_const

theorem elliptic_continuousAt (x : ℝ) (hx : |x| < 1) : ContinuousAt K x := by
  have he : K = fun x : ℝ => (Real.pi/2)*M x := by
    funext x
    rw [M]
    field_simp
  rw [he]
  exact continuousAt_const.mul (FoldProofs.reference_continuousAt x (abs_lt.mp hx))

theorem complementary_modulus_lt_one (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    |Real.sqrt (1-(t/4)^2)| < 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
  nlinarith

def freeBoundaryBound (t : ℝ) : ℝ :=
  (2/Real.pi)*(K (t/4)/4+K (Real.sqrt (1-(t/4)^2))/4)

theorem quarter_majorant_split (t φ : ℝ) : quarterMajorant t φ =
    (Real.sqrt (t^2-16*Real.cos φ^2))⁻¹+(Real.sqrt (16*Real.cos φ^2-t^2))⁻¹ := by
  by_cases hp : 0 ≤ t^2-16*Real.cos φ^2
  · rw [quarterMajorant,abs_of_nonneg hp,Real.sqrt_eq_zero'.mpr (by linarith : 16*Real.cos φ^2-t^2 ≤ 0),inv_zero,add_zero]
  · have hn := lt_of_not_ge hp
    rw [quarterMajorant,abs_of_neg hn,Real.sqrt_eq_zero'.mpr hn.le,inv_zero,zero_add]
    congr 2
    ring

/-- A.1's dominated boundary passage also bounds the Green functions
uniformly in the upper height on compact intervals of regular levels. -/
theorem free_green_boundary_bound (t y : ℝ) (ht : 0 < t) (ht4 : t < 4) (hy : 0 < y) :
    ‖freeGreen ((t:ℂ)+Complex.I*y)‖ ≤ freeBoundaryBound t := by
  have habs : 0 < |t| := by rwa [abs_of_pos ht]
  have habs4 : |t| < 4 := by rwa [abs_of_pos ht]
  have hi := quarter_majorant_integrable t habs habs4
  have hb : ∀ᵐ φ ∂volume.restrict (Ioc (0:ℝ) (Real.pi/2)),
      ‖quarterKernel ((t:ℂ)+Complex.I*y) φ‖ ≤ quarterMajorant t φ := by
    filter_upwards [quarter_crossing_ae t habs habs4] with φ hφ
    exact quarter_kernel_majorant t y φ hφ
  have hn := norm_integral_le_of_norm_le hi.1 hb
  have hr := real_arc_substitution t ht ht4
  have him := imaginary_arc_substitution t ht ht4
  have he : (∫ φ in (0:ℝ)..Real.pi/2, quarterMajorant t φ) =
      K (t/4)/4+K (Real.sqrt (1-(t/4)^2))/4 := by
    simp_rw [quarter_majorant_split]
    rw [intervalIntegral.integral_add hr.2 him.2,hr.1,him.1]
  rw [free_green_quadrant _ (by simpa using hy),norm_mul]
  have hc : ‖(2/Real.pi:ℂ)‖ = 2/Real.pi := by
    norm_num [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hc]
  change _ ≤ (2/Real.pi)*(K (t/4)/4+K (Real.sqrt (1-(t/4)^2))/4)
  rw [← he]
  simp only [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem free_boundary_bound_continuousOn : ContinuousOn freeBoundaryBound (Ioo (0:ℝ) 4) := by
  intro t ht
  have h1 : ContinuousAt (fun u : ℝ => K (u/4)) t :=
    (elliptic_continuousAt (t/4) (by
      rw [abs_of_pos (div_pos ht.1 (by norm_num))]
      linarith [ht.2])).comp (f := fun u : ℝ => u/4) (x := t) (by fun_prop)
  have h2 : ContinuousAt (fun u : ℝ => K (Real.sqrt (1-(u/4)^2))) t :=
    (elliptic_continuousAt _ (complementary_modulus_lt_one t ht.1 ht.2)).comp
      (f := fun u : ℝ => Real.sqrt (1-(u/4)^2)) (x := t) (by fun_prop)
  exact (((h1.div_const 4).add (h2.div_const 4)).const_mul (2/Real.pi)).continuousWithinAt

theorem free_poisson_positive_limit (t : ℝ) (ht : 0 < t) (ht4 : t < 4) :
    Tendsto (fun y : ℝ => ∫ s : ℝ, realPoisson y t s ∂freeLaw)
      (𝓝[>] (0:ℝ)) (𝓝 (freeDensity t)) := by
  haveI := free_probability
  have hh := ((Complex.continuous_im.tendsto _).comp (free_green_positive_boundary t ht ht4)).neg.div_const Real.pi
  have he : -(((M (t/4)/4:ℝ):ℂ)-Complex.I*(K (Real.sqrt (1-(t/4)^2))/(2*Real.pi):ℝ)).im/Real.pi =
      freeDensity t := by
    rw [freeDensity,if_pos (by rwa [abs_of_pos ht])]
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,mul_zero,one_mul,zero_add,zero_sub,neg_neg]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (finite_cauchy_poisson freeLaw t y hy).symm

/-- Stieltjes inversion on a compact positive regular interval, using
the common bound furnished by the two A.1 arc majorants. -/
theorem free_positive_interval_mass (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4) :
    (freeLaw (Ioo a b)).toReal = ∫ t in a..b, freeDensity t := by
  haveI := free_probability
  have hc := free_boundary_bound_continuousOn.mono (show Icc a b ⊆ Ioo (0:ℝ) 4 from
    fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  apply stieltjes_interval freeLaw a b (B/Real.pi) hab (free_no_atoms a) (free_no_atoms b)
  · intro t ht
    exact free_poisson_positive_limit t (ha.trans ht.1) (ht.2.trans_lt hb)
  · intro y hy t ht
    rw [finite_cauchy_poisson freeLaw t y hy]
    rw [norm_div,norm_neg]
    simp only [Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply (Complex.abs_im_le_norm _).trans
    exact (free_green_boundary_bound t y (ha.trans ht.1) (ht.2.trans_lt hb) hy).trans
      (hB ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩)

end HarperSquare.ProveSiteRes
