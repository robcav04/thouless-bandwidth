import HarperSquare.ProveSiteRes.HeightKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Asymptotics
namespace HarperSquare.ProveSiteRes

theorem inverse_sqrt_norm_locally_integrable :
    LocallyIntegrable (fun u : ℝ => (Real.sqrt ‖u‖)⁻¹) := by
  apply locallyIntegrable_of_norm_le_rpow (E := ℝ) (C := 1) (α := (1/2:ℝ))
    (by norm_num) (by norm_num)
  · apply Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),one_mul,
      Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow]
  · fun_prop

/-- A.2 Step 2: at a simple crossing, the reciprocal square root is
bounded by a constant times the reciprocal square root of distance.
This formalizes the local integrability argument printed after the
east-angle boundary majorant; no elliptic substitution is involved. -/
theorem simple_zero_inverse_sqrt_integrable {F : ℝ → ℝ} (hF : Measurable F)
    {a d : ℝ} (ha : F a = 0) (hd : HasDerivAt F d a) (hd0 : d ≠ 0) :
    IntegrableAtFilter (fun x => (Real.sqrt |F x|)⁻¹) (𝓝 a) volume := by
  have hdf : HasDerivAtFilter F d (𝓝 a ×ˢ pure a) := hd
  have ht := (hdf.isTheta_sub hd0).isBigO_symm.comp_tendsto prod_pure.ge
  obtain ⟨C,hC,hbound⟩ := ht.exists_pos
  have hb : ∀ᶠ x in 𝓝 a, ‖x-a‖ ≤ C*|F x| := by
    have hh := hbound.bound
    simpa only [Function.comp_def,ha,sub_zero,Real.norm_eq_abs] using hh
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight (-a)
  have hmodel : IntegrableAtFilter (fun x : ℝ => (Real.sqrt ‖x-a‖)⁻¹) (𝓝 a) volume := by
    have hm := e.measurableEmbedding.integrableAtFilter_map_iff
      (l := 𝓝 a) (μ := volume) (f := fun u : ℝ => (Real.sqrt ‖u‖)⁻¹)
    have he : Measure.map e volume = volume := (measurePreserving_add_right volume (-a)).map_eq
    rw [he,e.map_nhds_eq,show e a = 0 by simp [e]] at hm
    simpa only [e,Homeomorph.coe_addRight,add_neg_cancel,Function.comp_def,sub_eq_add_neg]
      using hm.mp (inverse_sqrt_norm_locally_integrable 0)
  obtain ⟨U,hU,hi⟩ := hmodel
  obtain ⟨V,hVU,hVo,haV⟩ := mem_nhds_iff.mp hU
  have hVm : MeasurableSet (V ∩ {x | ‖x-a‖ ≤ C*|F x|}) :=
    hVo.measurableSet.inter (measurableSet_le (by fun_prop)
      (show Measurable (fun x : ℝ => C*|F x|) from by fun_prop))
  refine ⟨V ∩ {x | ‖x-a‖ ≤ C*|F x|},inter_mem (hVo.mem_nhds haV) hb,?_⟩
  refine (hi.mono_set (fun x hx => hVU hx.1)).const_mul (Real.sqrt C) |>.mono' (by fun_prop) ?_
  filter_upwards [self_mem_ae_restrict hVm]
    with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  by_cases hxa : x = a
  · simp [hxa,ha]
  · have hdist : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
    have hxb : ‖x-a‖ ≤ C*|F x| := hx.2
    have hFx : 0 < |F x| := (mul_pos_iff_of_pos_left hC).mp (hdist.trans_le hxb)
    have hs : Real.sqrt ‖x-a‖ ≤ Real.sqrt C*Real.sqrt |F x| := by
      rw [← Real.sqrt_mul hC.le]
      exact Real.sqrt_le_sqrt hx.2
    have he : (1:ℝ)/Real.sqrt |F x| ≤ Real.sqrt C/Real.sqrt ‖x-a‖ :=
      (div_le_div_iff₀ (Real.sqrt_pos.mpr hFx) (Real.sqrt_pos.mpr hdist)).mpr
        (by simpa only [one_mul] using hs)
    simpa only [one_div,div_eq_mul_inv,one_mul] using he

end HarperSquare.ProveSiteRes
