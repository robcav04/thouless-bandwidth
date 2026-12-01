import HarperSquare.FoldProofs.CompactDensity

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem intervalDensity_continuousAt (F : ℝ → ℝ) (hF : AnalyticOnNhd ℝ F univ)
    (hdF : AnalyticOnNhd ℝ (deriv F) univ) (hnot : ¬ ∃ c : ℝ, ∀ x, F x=c)
    (a b s : ℝ) (ha : F a ≠ s) (hb : F b ≠ s)
    (hr : ∀ E ∈ intervalFibre F a b s, deriv F E ≠ 0) :
    ContinuousAt (intervalDensity F a b) s := by
  classical
  letI : Fintype (intervalFibre F a b s) :=
    (analytic_finite_fibre F hF hnot (Icc a b) isCompact_Icc s).fintype
  obtain ⟨e,he,hea,hnear⟩ := compact_regular_branches F hF hnot a b s ha hb hr
  have hsum : ContinuousAt (fun y => ∑ i, |(deriv F (e i y))⁻¹|) s := by
    apply tendsto_finsetSum
    intro i hi
    change ContinuousAt (fun y => |(deriv F (e i y))⁻¹|) s
    apply ContinuousAt.abs
    apply ContinuousAt.inv₀
    · exact (hdF (e i s) (mem_univ _)).continuousAt.comp (hea i).continuousAt
    · simpa only [he i] using hr i.val i.property
  have heq : intervalDensity F a b =ᶠ[𝓝 s] (fun y => ∑ i, |(deriv F (e i y))⁻¹|) := by
    filter_upwards [hnear] with y hy
    exact intervalDensity_eq_sum F a b y (fun i => e i y)
      (fun i => ⟨⟨(hy.1 i).1.1.le,(hy.1 i).1.2.le⟩,(hy.1 i).2⟩) hy.2.1 hy.2.2
  exact hsum.congr_of_eventuallyEq heq

theorem intervalDensity_measurable (F : ℝ → ℝ) (hF : AnalyticOnNhd ℝ F univ)
    (hdF : AnalyticOnNhd ℝ (deriv F) univ) (hder : ∃ E, deriv F E ≠ 0)
    (hnot : ¬ ∃ c : ℝ, ∀ x, F x=c) (a b : ℝ) : Measurable (intervalDensity F a b) := by
  classical
  let C : Set ℝ := {F a,F b} ∪ F '' {E ∈ Icc a b | deriv F E=0}
  have hCf : C.Finite := (Set.toFinite {F a,F b}).union
    ((analytic_finite_zeros (deriv F) hdF hder _ isCompact_Icc).image F)
  apply ContinuousOn.measurable_of_countable_compl (s := Cᶜ) _ (by simpa using hCf.countable)
  intro s hs
  apply (intervalDensity_continuousAt F hF hdF hnot a b s
    (fun h => hs (Or.inl (by simp [h]))) (fun h => hs (Or.inl (by simp [h]))) ?_).continuousWithinAt
  intro E hE hzero
  exact hs (Or.inr ⟨E,⟨hE.1,hzero⟩,hE.2⟩)

end HarperSquare.FoldProofs
