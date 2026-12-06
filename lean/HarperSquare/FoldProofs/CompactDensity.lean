import HarperSquare.FoldProofs.CompactCoarea

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem compact_coarea (F : ℝ → ℝ) (hF : AnalyticOnNhd ℝ F univ)
    (hdF : AnalyticOnNhd ℝ (deriv F) univ) (hder : ∃ E, deriv F E ≠ 0)
    (hnot : ¬ ∃ c : ℝ, ∀ x, F x=c) (a b : ℝ) :
    Measure.map F (volume.restrict (Icc a b))=densityMeasure (intervalDensity F a b) := by
  classical
  let C : Set ℝ := {F a,F b} ∪ F '' {E ∈ Icc a b | deriv F E=0}
  have hCf : C.Finite := (Set.toFinite {F a,F b}).union
    ((analytic_finite_zeros (deriv F) hdF hder _ isCompact_Icc).image F)
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x (mem_univ x)).continuousAt
  have hpre : (F ⁻¹' C ∩ Icc a b).Finite := by
    have he : F ⁻¹' C ∩ Icc a b=⋃ s ∈ C, intervalFibre F a b s := by
      ext E
      simp only [mem_inter_iff,mem_preimage,mem_iUnion,intervalFibre,mem_setOf_eq]
      aesop
    rw [he]
    exact hCf.biUnion fun s _ => analytic_finite_fibre F hF hnot _ isCompact_Icc s
  have hc₁ : Measure.map F (volume.restrict (Icc a b)) C=0 := by
    rw [Measure.map_apply hc.measurable hCf.measurableSet,
      Measure.restrict_apply (hc.measurable hCf.measurableSet)]
    exact hpre.measure_zero volume
  have hc₂ : densityMeasure (intervalDensity F a b) C=0 :=
    withDensity_absolutelyContinuous volume _ (hCf.measure_zero volume)
  have hlocal : ∀ x : ↥(Cᶜ), ∃ V : Set ℝ, IsOpen V ∧ x.val ∈ V ∧
      (Measure.map F (volume.restrict (Icc a b))).restrict V=
        (densityMeasure (intervalDensity F a b)).restrict V := by
    intro x
    have ha : F a ≠ x.val := fun h => x.property (Or.inl (by simp [h]))
    have hb : F b ≠ x.val := fun h => x.property (Or.inl (by simp [h]))
    have hr : ∀ E ∈ intervalFibre F a b x.val, deriv F E ≠ 0 := by
      intro E hE hzero
      exact x.property (Or.inr ⟨E,⟨hE.1,hzero⟩,hE.2⟩)
    letI : Fintype (intervalFibre F a b x.val) :=
      (analytic_finite_fibre F hF hnot (Icc a b) isCompact_Icc x.val).fintype
    obtain ⟨e,he,hea,hnear⟩ := compact_regular_branches F hF hnot a b x.val ha hb hr
    have hall := (eventually_all.mpr fun i => (hea i).eventually_analyticAt).and hnear
    obtain ⟨V,hV,hVo,hxV⟩ := eventually_nhds_iff.mp hall
    refine ⟨V,hVo,hxV,(Measure.restrict_congr_meas hVo.measurableSet).mpr ?_⟩
    intro s hsV hs
    exact compact_coarea_chart F hF a b V hVo e (fun y hy =>
      ⟨(hV y hy).1,(hV y hy).2⟩) s hs hsV
  choose V hVo hxV hVeq using hlocal
  have : Nonempty ↥(Cᶜ) := let ⟨x,hx⟩ := hCf.exists_notMem; ⟨⟨x,hx⟩⟩
  have hcover : Cᶜ ⊆ ⋃ x, V x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  obtain ⟨c,hc⟩ := (HereditarilyLindelofSpace.isLindelof Cᶜ).indexed_countable_subcover V hVo hcover
  have hregular : (Measure.map F (volume.restrict (Icc a b))).restrict Cᶜ=
      (densityMeasure (intervalDensity F a b)).restrict Cᶜ :=
    Measure.restrict_congr_mono hc (Measure.restrict_iUnion_congr.mpr fun n => hVeq (c n))
  have hcritical : (Measure.map F (volume.restrict (Icc a b))).restrict C=
      (densityMeasure (intervalDensity F a b)).restrict C := by
    rw [Measure.restrict_eq_zero.mpr hc₁,Measure.restrict_eq_zero.mpr hc₂]
  have htotal := Measure.restrict_union_congr.mpr ⟨hregular,hcritical⟩
  simpa using htotal

end HarperSquare.FoldProofs
