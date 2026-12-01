import HarperSquare.ProveSiteRes.HeightBasics
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def radialGrowthDerivative (u : ℝ) : ℝ := (Real.sqrt (u*(u+4)))⁻¹

/-- A.2 Step 2: the growing-root derivative has an integrable inverse
square-root threshold. Its primitive vanishes at the threshold. -/
theorem radial_growth_primitive (v : ℝ) (hv : 0 ≤ v) :
    IntervalIntegrable radialGrowthDerivative volume 0 v ∧
    (∫ u in (0:ℝ)..v, radialGrowthDerivative u) = Real.arcosh (1+v/2) := by
  have hc : ContinuousOn (fun u : ℝ => (Real.sqrt (u+4))⁻¹) (uIcc 0 v) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro u hu
    rw [uIcc_of_le hv] at hu
    exact (Real.sqrt_pos.mpr (by linarith [hu.1])).ne'
  have hi := (intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := v) (by norm_num : (-1:ℝ) < -(1/2:ℝ))).mul_continuousOn hc
  have hie : IntervalIntegrable radialGrowthDerivative volume 0 v := by
    apply hi.congr
    intro u hu
    rw [uIoc_of_le hv] at hu
    dsimp only
    rw [radialGrowthDerivative,Real.sqrt_mul hu.1.le,mul_inv_rev,
      Real.rpow_neg hu.1.le,← Real.sqrt_eq_rpow]
    ring
  have hf : ContinuousOn (fun u : ℝ => Real.arcosh (1+u/2)) (Icc 0 v) := by
    apply Real.continuousOn_arcosh.comp (by fun_prop)
    intro u hu
    change 1 ≤ 1+u/2
    linarith [hu.1]
  have hd : ∀ u ∈ Ioo (0:ℝ) v, HasDerivAt (fun u : ℝ => Real.arcosh (1+u/2))
      (radialGrowthDerivative u) u := by
    intro u hu
    have h := (Real.hasDerivAt_arcosh (x := 1+u/2) (by change 1 < 1+u/2; linarith [hu.1])).comp u
      (((hasDerivAt_id u).div_const 2).const_add 1)
    have he : u*(u+4) = 4*((1+u/2)^2-1) := by ring
    have hs : Real.sqrt (u*(u+4)) = 2*Real.sqrt ((1+u/2)^2-1) := by
      rw [he,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    have hh : HasDerivAt (fun w : ℝ => Real.arcosh (1+w/2))
        ((Real.sqrt ((1+u/2)^2-1))⁻¹*(1/2)) u := by
      simpa only [Function.comp_def,id_eq,one_div] using h
    have heq : radialGrowthDerivative u = (Real.sqrt ((1+u/2)^2-1))⁻¹*(1/2) := by
      rw [radialGrowthDerivative,hs,mul_inv_rev]
      ring
    rwa [← heq] at hh
  refine ⟨hie,?_⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv hf hd hie
  simpa only [zero_div,add_zero,Real.arcosh_zero,sub_zero] using hh

def thresholdDerivative (s c : ℝ) : ℝ :=
  if c+2 < s then (Real.sqrt ((s-c)^2-4))⁻¹ else 0

theorem thresholdDerivative_nonnegative (s c : ℝ) : 0 ≤ thresholdDerivative s c := by
  unfold thresholdDerivative
  split_ifs <;> positivity

theorem thresholdDerivative_measurable :
    Measurable (fun p : ℝ × ℝ => thresholdDerivative p.1 p.2) := by
  unfold thresholdDerivative
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

theorem growth_above_threshold (t c : ℝ) (hc : -2 ≤ c) (hc' : c ≤ 2) (ht : 0 ≤ t) :
    growth (t-c) = if c+2 < t then Real.arcosh (1+(t-(c+2))/2) else 0 := by
  by_cases hg : c+2 < t
  · have hp : 0 < t-c := by linarith
    rw [growth_arcosh,abs_of_pos hp,max_eq_right (by linarith : (1:ℝ) ≤ (t-c)/2),if_pos hg]
    congr 1
    ring
  · have ha : |t-c| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [growth,if_neg (not_lt.mpr ha),if_neg hg]

/-- A.2 Step 2: integrate the nonnegative growing-root derivative from
the threshold, with zero contribution below it. -/
theorem growth_threshold_primitive (c t : ℝ) (hc : -2 ≤ c) (hc' : c ≤ 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => thresholdDerivative s c) volume 0 t ∧
    (∫ s in (0:ℝ)..t, thresholdDerivative s c) = growth (t-c) := by
  let L : ℝ := c+2
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have he (s : ℝ) : radialGrowthDerivative (s-L) = (Real.sqrt ((s-c)^2-4))⁻¹ := by
    dsimp [radialGrowthDerivative,L]
    congr 2
    ring
  have hbelow (b : ℝ) (hb : 0 ≤ b) (hbL : b ≤ L) :
      IntervalIntegrable (fun s => thresholdDerivative s c) volume 0 b ∧
      (∫ s in (0:ℝ)..b, thresholdDerivative s c) = 0 := by
    have hz (s : ℝ) (hs : s ∈ uIcc 0 b) : thresholdDerivative s c = 0 := by
      rw [uIcc_of_le hb] at hs
      rw [thresholdDerivative,if_neg (by dsimp [L] at hbL; linarith [hs.2])]
    constructor
    · apply (intervalIntegrable_const (μ := volume) (a := 0) (b := b) (c := (0:ℝ))).congr
      intro s hs
      exact (hz s (uIoc_subset_uIcc hs)).symm
    · calc
        _ = ∫ _s in (0:ℝ)..b, (0:ℝ) := intervalIntegral.integral_congr hz
        _ = 0 := by simp
  by_cases hg : L < t
  · have hv := radial_growth_primitive (t-L) (by linarith)
    have hshift := hv.1.comp_sub_right L
    simp only [zero_add,sub_add_cancel] at hshift
    have ha : IntervalIntegrable (fun s => thresholdDerivative s c) volume L t := by
      apply hshift.congr
      intro s hs
      rw [uIoc_of_le hg.le] at hs
      dsimp only
      rw [he,thresholdDerivative,if_pos hs.1]
    have hlow := hbelow L hL le_rfl
    refine ⟨hlow.1.trans ha,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hlow.1 ha,hlow.2,zero_add]
    have hsub : (∫ s in L..t, thresholdDerivative s c) =
        ∫ u in (0:ℝ)..t-L, radialGrowthDerivative u := by
      calc
        _ = ∫ s in L..t, radialGrowthDerivative (s-L) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hg.le
          intro s hs
          dsimp only
          rw [he,thresholdDerivative,if_pos hs.1]
        _ = _ := by rw [intervalIntegral.integral_comp_sub_right,sub_self]
    rw [hsub,hv.2,growth_above_threshold t c hc hc' ht,if_pos hg]
  · have hlow := hbelow t ht (not_lt.mp hg)
    refine ⟨hlow.1,?_⟩
    rw [hlow.2,growth_above_threshold t c hc hc' ht,if_neg hg]

end HarperSquare.ProveSiteRes
