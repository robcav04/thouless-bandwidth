import HarperSquare.FoldProofs.ExteriorWeight

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem exterior_near_edges_bound (G : ℝ → ℝ)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (1:ℝ), 1 < y → G y ≤ C)
    (hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (-1:ℝ), 1 < -y → G y ≤ C) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ y ∈ exterior, |y| < 1+ε → G y ≤ C := by
  obtain ⟨Cp, hCp, hp⟩ := hp
  obtain ⟨Cm, hCm, hm⟩ := hm
  obtain ⟨ep, hep, hp⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨em, hem, hm⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨min ep em, Cp+Cm, lt_min hep hem, by positivity, ?_⟩
  intro y hy hnear
  change 1 < |y| at hy
  by_cases hpos : 0 ≤ y
  · rw [abs_of_nonneg hpos] at hy hnear
    have hd : dist y 1 < ep := by
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < y-1)]
      linarith [min_le_left ep em]
    exact (hp hd hy).trans (by linarith)
  · rw [abs_of_nonpos (le_of_not_ge hpos)] at hy hnear
    have hd : dist y (-1) < em := by
      rw [Real.dist_eq, abs_of_neg (by linarith : y-(-1) < 0)]
      linarith [min_le_right ep em]
    exact (hm hd hy).trans (by linarith)

theorem exterior_weighted_integrable (G : ℝ → ℝ) (hG : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hlocal : ∀ a b : ℝ, IntegrableOn G (Icc a b))
    (ε C T D : ℝ) (hε : 0 < ε) (hC : 0 < C) (hT : 0 < T) (hD : 0 < D)
    (hedge : ∀ y ∈ exterior, |y| < 1+ε → G y ≤ C)
    (htail : ∀ y : ℝ, T ≤ |y| → G y ≤ D) :
    IntegrableOn (fun y => exteriorWeight y*G y) exterior := by
  classical
  let R := max T (1+ε)
  let B := (1+ε)^2-1
  let W := (Real.sqrt B)⁻¹
  have hB : 0 < B := by dsimp [B]; nlinarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hext : MeasurableSet exterior := by unfold exterior; measurability
  have hw : Measurable exteriorWeight := by unfold exteriorWeight; fun_prop
  have hiw : Integrable (exterior.indicator exteriorWeight) :=
    (integrable_indicator_iff hext).mpr exteriorWeight_integrable
  have hiG : Integrable ((Icc (-R) R).indicator G) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hlocal (-R) R)
  have hi := (hiw.const_mul (C+D)).add (hiG.const_mul W)
  rw [← integrable_indicator_iff hext]
  apply hi.mono' ((hw.mul hG).indicator hext).aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  change ‖exterior.indicator (fun x => exteriorWeight x*G x) y‖ ≤
    (C+D)*exterior.indicator exteriorWeight y + W*(Icc (-R) R).indicator G y
  have hw0 := exteriorWeight_nonneg y
  have hm0 : 0 ≤ W*(Icc (-R) R).indicator G y := by
    apply mul_nonneg hW
    exact indicator_nonneg (fun x _ => hn x) y
  have hew0 : 0 ≤ (C+D)*exterior.indicator exteriorWeight y := by
    apply mul_nonneg (by positivity)
    exact indicator_nonneg (fun x _ => exteriorWeight_nonneg x) y
  by_cases hy : y ∈ exterior
  · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (hn y))]
    rw [indicator_of_mem hy]
    by_cases hnear : |y| < 1+ε
    · have hh := mul_le_mul_of_nonneg_left (hedge y hy hnear) hw0
      nlinarith [mul_nonneg hD.le hw0]
    · by_cases hfar : T ≤ |y|
      · have hh := mul_le_mul_of_nonneg_left (htail y hfar) hw0
        nlinarith [mul_nonneg hC.le hw0]
      · have hmem : y ∈ Icc (-R) R := abs_le.mp
          ((le_of_lt (lt_of_not_ge hfar)).trans (le_max_left _ _))
        rw [indicator_of_mem hmem]
        have hya : 1+ε ≤ |y| := le_of_not_gt hnear
        have hs : B ≤ y^2-1 := by dsimp [B]; nlinarith [sq_abs y]
        have hroot : Real.sqrt B ≤ |y| * Real.sqrt (y^2-1) := by
          have hh := Real.sqrt_le_sqrt hs
          have h1 : 1 ≤ |y| := by linarith
          exact hh.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1)
        have hweight : exteriorWeight y ≤ W := by
          exact (inv_le_inv₀ ((Real.sqrt_pos.mpr hB).trans_le hroot)
            (Real.sqrt_pos.mpr hB)).mpr hroot
        have hh := mul_le_mul_of_nonneg_right hweight (hn y)
        nlinarith [mul_nonneg (show 0 ≤ C+D by positivity) hw0]
  · rw [indicator_of_notMem hy, norm_zero]
    exact add_nonneg hew0 hm0

end HarperSquare.FoldProofs
