import HarperSquare.ProveSiteRes.ArcSubstitutions

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem free_law_circle : freeLaw =
    Measure.map circleDispersion (circleLaw.prod circleLaw) := by
  rw [circle_map_lift _ (by
    unfold circleDispersion
    exact ((circleCos_continuous.comp continuous_fst).const_mul 2 |>.add
      ((circleCos_continuous.comp continuous_snd).const_mul 2)).measurable)]
  rfl

theorem circleCos_halfturn (u : PhaseCircle) : circleCos (u+(Real.pi:PhaseCircle)) =
    -circleCos u := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [← AddCircle.coe_add,circleCos_coe,circleCos_coe,Real.cos_add_pi]

/-- A.1: simultaneous half turns give the symmetry of the free-square
site law. This proof uses the uniform Fourier law directly. -/
theorem free_law_even : Measure.map (fun x : ℝ => -x) freeLaw = freeLaw := by
  let μ := circleLaw.prod circleLaw
  let h : PhaseTorus := ((Real.pi:PhaseCircle),(Real.pi:PhaseCircle))
  have hm : Measurable circleDispersion := by
    unfold circleDispersion
    exact ((circleCos_continuous.comp continuous_fst).const_mul 2 |>.add
      ((circleCos_continuous.comp continuous_snd).const_mul 2)).measurable
  rw [free_law_circle,Measure.map_map (by fun_prop) hm]
  calc
    _ = Measure.map (fun p : PhaseTorus => circleDispersion (p+h)) μ := by
      congr 1
      funext p
      simp only [Function.comp_apply,circleDispersion,Prod.fst_add,Prod.snd_add,h,
        circleCos_halfturn]
      ring
    _ = Measure.map circleDispersion (Measure.map (fun p : PhaseTorus => p+h) μ) :=
      (Measure.map_map hm (by fun_prop)).symm
    _ = _ := by rw [map_add_right_eq_self]

theorem free_green_reflection (z : ℂ) : freeGreen (-conj z) = -conj (freeGreen z) := by
  rw [freeGreen,← free_law_even,integral_map (by fun_prop) (by fun_prop)]
  rw [freeGreen,← integral_conj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with s
  simp only [map_inv₀,map_sub,Complex.conj_ofReal,Complex.ofReal_neg,sub_neg_eq_add]
  rw [show -conj z+(s:ℂ) = -(conj z-(s:ℂ)) by ring,inv_neg]

/-- A.1 (A.1): the positive-level arc calculation and spectral reflection
give the full signed upper boundary value. -/
theorem free_green_boundary (t : ℝ) (ht : 0 < |t|) (ht4 : |t| < 4) :
    Tendsto (fun y : ℝ => freeGreen ((t:ℂ)+Complex.I*y)) (𝓝[>] (0:ℝ))
      (𝓝 (((realSign t*M (t/4)/4:ℝ):ℂ)-
        Complex.I*(K (Real.sqrt (1-(t/4)^2))/(2*Real.pi):ℝ))) := by
  rcases lt_or_gt_of_ne (abs_pos.mp ht) with hneg | hpos
  · have h := (Complex.continuous_conj.tendsto _).comp
      (free_green_positive_boundary (-t) (by linarith) (by simpa [abs_of_neg hneg] using ht4))
    have hn := h.neg
    convert hn using 1
    · funext y
      simp only [Function.comp_def]
      rw [← free_green_reflection]
      congr 1
      simp [add_comm]
    · have hM : M (-t/4) = M (t/4) := by
        unfold M K delta
        congr 3
        funext φ
        congr 3
        ring
      have hs : realSign t = -1 := by simp [realSign,not_lt.mpr hneg.le,hneg]
      have hc : 1-(-t/4)^2 = 1-(t/4)^2 := by ring
      rw [hs,hM,hc]
      simp only [map_sub,map_mul,map_div₀,Complex.conj_I,Complex.conj_ofReal,
        _root_.map_ofNat,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
        Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
  · have hs : realSign t = 1 := by simp [realSign,hpos]
    rw [hs,one_mul]
    exact free_green_positive_boundary t hpos (by simpa [abs_of_pos hpos] using ht4)

end HarperSquare.ProveSiteRes
