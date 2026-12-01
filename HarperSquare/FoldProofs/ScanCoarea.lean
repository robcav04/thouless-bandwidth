import HarperSquare.FoldProofs.ScanParameters

noncomputable section
set_option maxHeartbeats 1000000
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem phaseDensity_intervalDensity (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0)
    (s : ℝ) (hs : s ≠ scanLevel f k Real.pi) :
    phaseDensity f k s=(f.q/(2*|Real.sin k|))*intervalDensity (scanLevel f k) (-Real.pi) Real.pi s := by
  classical
  obtain ⟨e,heval⟩ := phase_fibre_equiv f k s hs
  have he : (∑' z : phaseRoots f k s, ‖(Dtheta f (rapidity k) z.val)⁻¹‖)=
      ∑' θ : intervalFibre (scanLevel f k) (-Real.pi) Real.pi s,
        ‖(Dtheta f (rapidity k) (phase θ.val))⁻¹‖ := by
    simpa only [heval] using (e.tsum_eq (fun z => ‖(Dtheta f (rapidity k) z.val)⁻¹‖)).symm
  have hF : AnalyticOnNhd ℝ (scanLevel f k) univ := fun θ _ => scanLevel_analytic f k θ
  letI : Fintype (intervalFibre (scanLevel f k) (-Real.pi) Real.pi s) :=
    (analytic_finite_fibre _ hF (scanLevel_nonconstant f k hk) _ isCompact_Icc s).fintype
  rw [phaseDensity,he,intervalDensity,tsum_fintype,tsum_fintype]
  simp_rw [scanLevel_inverse_deriv]
  rw [← Finset.mul_sum]
  ring

theorem phaseDensity_ae_intervalDensity (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    phaseDensity f k =ᵐ[volume]
      (fun s => (f.q/(2*|Real.sin k|))*intervalDensity (scanLevel f k) (-Real.pi) Real.pi s) := by
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ scanLevel f k Real.pi from
    (Set.finite_singleton _).measure_zero volume |> compl_mem_ae_iff.mpr] with s hs
  exact phaseDensity_intervalDensity f k hk s hs

theorem phaseDensity_measurable (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    Measurable (phaseDensity f k) := by
  classical
  have hF : AnalyticOnNhd ℝ (scanLevel f k) univ := fun θ _ => scanLevel_analytic f k θ
  have hm := (intervalDensity_measurable _ hF hF.deriv (scanLevel_deriv_nonzero f k hk)
    (scanLevel_nonconstant f k hk) (-Real.pi) Real.pi).const_mul (f.q/(2*|Real.sin k|))
  have he : phaseDensity f k=(fun s => if s=scanLevel f k Real.pi then
      phaseDensity f k (scanLevel f k Real.pi) else
      (f.q/(2*|Real.sin k|))*intervalDensity (scanLevel f k) (-Real.pi) Real.pi s) := by
    funext s
    split_ifs with hs
    · rw [hs]
    · exact phaseDensity_intervalDensity f k hk s hs
  rw [he]
  exact Measurable.ite (measurableSet_singleton _) measurable_const hm

theorem phaseScan_coarea (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    phaseScan f k=densityMeasure (phaseDensity f k) := by
  have hF : AnalyticOnNhd ℝ (scanLevel f k) univ := fun θ _ => scanLevel_analytic f k θ
  rw [phaseScan,scan_map_centered,compact_coarea _ hF hF.deriv
    (scanLevel_deriv_nonzero f k hk) (scanLevel_nonconstant f k hk)]
  unfold densityMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [phaseDensity_ae_intervalDensity f k hk] with s hs
  rw [hs,ENNReal.ofReal_mul (by positivity)]
  rfl

end HarperSquare.FoldProofs
