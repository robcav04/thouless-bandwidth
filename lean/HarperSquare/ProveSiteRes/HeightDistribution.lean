import HarperSquare.ProveSiteRes.HeightWindows
import HarperSquare.BandLaw
import HarperSquare.FoldProofs.ExteriorWeight
import HarperSquare.FoldProofs.ReferenceProfile

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem energy_height_window (f : Flux) (J : Set ℝ) (hJ : MeasurableSet J) :
    (f.q:ℝ)*(volume {E : ℝ | E ∈ fullSpectrum f ∧
        (f.q:ℝ)*eastLyapunov f E ∈ J}).toReal =
      4*(∫ x in heightWindow J, g f x) := by
  have hs := height_window_measurable J hJ
  -- Section 2's compact-preimage/coarea argument supplies A.2 Step 3's L¹ input.
  have hG : IntegrableOn (g f) closedBand :=
    FoldProofs.density_integrableOn_Icc f (prop1_polynomial f).2.1 (-1) 1
  have hpre : (fun E : ℝ => (P f).eval E/4) ⁻¹' heightWindow J =
      {E : ℝ | E ∈ fullSpectrum f ∧ (f.q:ℝ)*eastLyapunov f E ∈ J} := by
    ext E
    rw [prop1_spectrum]
    simp only [mem_preimage,heightWindow,mem_inter_iff,closedBand,mem_Icc,mem_setOf_eq,
      scaledHeight,show 4*((P f).eval E/4) = (P f).eval E by ring]
    have hid : (f.q:ℝ)*eastLyapunov f E = height ((P f).eval E) := averaged_transfer_growth f E
    rw [hid]
    change (-1 ≤ (P f).eval E/4 ∧ (P f).eval E/4 ≤ 1) ∧ _ ↔
      |(P f).eval E| ≤ 4 ∧ _
    rw [abs_le]
    constructor <;> rintro ⟨⟨ha,hb⟩,hc⟩ <;> exact ⟨⟨by linarith,by linarith⟩,hc⟩
  have hm := congrArg (fun μ : Measure ℝ => μ (heightWindow J)) (prop1_coarea f)
  rw [energyMeasure,Measure.smul_apply,Measure.map_apply (by fun_prop) hs,hpre] at hm
  have hr := congrArg ENNReal.toReal hm
  rw [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (f.q:ℝ)/4),
    densityMeasure_toReal_set (g f) _ hs
      (hG.mono_set inter_subset_left) (density_nonnegative f)] at hr
  linear_combination 4*hr

/-- A.2 Step 3: the two symmetric inverse-height windows carry
8 Leb(J) of limiting scaled length. Their error is bounded by the same
whole-band L¹ error, independently of both J and the reduced numerator. -/
theorem height_distribution :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ J : Set ℝ, OrdConnected J → J ⊆ Icc 0 (4*catalan/Real.pi) →
      |(f.q:ℝ)*(volume {E : ℝ | E ∈ fullSpectrum f ∧
          (f.q:ℝ)*eastLyapunov f E ∈ J}).toReal - 8*(volume J).toReal| < ε := by
  intro ε hε
  obtain ⟨Q,hQ⟩ := density_theorem.convergence.l1
    (ε/8) (by positivity)
  refine ⟨Q,?_⟩
  intro f hf J hJ hsub
  have hJm := hJ.measurableSet
  have hs := height_window_measurable J hJm
  have hiG : IntegrableOn (g f) closedBand :=
    FoldProofs.density_integrableOn_Icc f (prop1_polynomial f).2.1 (-1) 1
  have hiM : IntegrableOn M closedBand := FoldProofs.reference_integrable_band
  have hiE : IntegrableOn (error f) closedBand := hiG.sub hiM
  have hscaled := energy_height_window f J hJm
  have hmass := height_window_mass J hJ hsub
  have he : (f.q:ℝ)*(volume {E : ℝ | E ∈ fullSpectrum f ∧
        (f.q:ℝ)*eastLyapunov f E ∈ J}).toReal - 8*(volume J).toReal =
      4*(∫ x in heightWindow J, error f x) := by
    rw [hscaled]
    rw [show (∫ x in heightWindow J, error f x) =
        (∫ x in heightWindow J, g f x)-(∫ x in heightWindow J, M x) from
      integral_sub (hiG.mono_set inter_subset_left) (hiM.mono_set inter_subset_left),hmass]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have hbound : |∫ x in heightWindow J, error f x| ≤ ∫ x in closedBand, ‖error f x‖ := by
    apply (show |∫ x in heightWindow J, error f x| ≤
        ∫ x in heightWindow J, ‖error f x‖ from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => error f x)).trans
    apply setIntegral_mono_set hiE.norm (Eventually.of_forall (fun x => norm_nonneg _))
    exact Eventually.of_forall (fun x hx => hx.1)
  have hnorm : (∫ x in closedBand, ‖error f x‖) = (lpError f 1 closedBand).toReal := by
    rw [lpError,ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hiE.aestronglyMeasurable]
    exact integral_norm_eq_lintegral_enorm hiE.aestronglyMeasurable
  have hsmall : (lpError f 1 closedBand).toReal ≤ ε/8 := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ ε/8)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hQ f hf).le
  rw [hnorm] at hbound
  nlinarith

end HarperSquare.ProveSiteRes

