import HarperSquare.ProveWalk.CompleteOrbitUniqueness
import HarperSquare.ProveWalk.ConjugateMeromorphic
import HarperSquare.ProveWalk.ShiftHeight
import HarperSquare.LayerProofs.Norms

/-! Proposition 7.3 Step 2: a reflection-fixed meromorphic
germ starts its complete orbit at an analytic disk multiplier. The
argument retains one-channel states, whose z-coordinate may have a pole. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma control_layerMultiplier (u : ℂ) (hu : u ≠ -Complex.I) :
    control (layerMultiplier u) = u := by
  have hd : u+Complex.I ≠ 0 := by
    intro he
    apply hu
    linear_combination he
  have he : 1-layerMultiplier u = 2*Complex.I/(u+Complex.I) := by
    unfold layerMultiplier
    field_simp [hd]
    ring
  have hm : 1-layerMultiplier u ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hd
  unfold control
  apply (div_eq_iff hm).mpr
  unfold layerMultiplier
  field_simp [hd]
  ring

lemma conj_tendsto_punctured_zero :
    Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [map_zero] using (Complex.continuous_conj.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff,mem_singleton_iff] at ht ⊢
    intro he
    apply ht
    have hc := congrArg (conj : ℂ → ℂ) he
    simpa only [Complex.conj_conj,map_zero] using hc

lemma complete_fixed_initial {f : Flux} {x : ℝ} (g : Preprint.LevelGerm f x)
    (hg : Preprint.FixedGerm g) (Γ : Preprint.CompleteLevelOrbit f x)
    (hΓu : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] g.u) (hΓz : Γ.z =ᶠ[𝓝[≠] (0:ℂ)] g.z) :
    AnalyticAt ℂ Γ.u 0 ∧ Γ.u 0 ≠ 0 ∧ Γ.u 0 ≠ -Complex.I ∧
      AnalyticAt ℂ Γ.w 0 ∧ ‖Γ.w 0‖ < 1 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
        Preprint.complexReflection f (Γ.u t,Γ.z t) := by
  obtain ⟨w,hwa,hwdisk,hw,hfixed⟩ := hg
  have hw1 : w 0 ≠ 1 := by intro he; simpa [he] using hwdisk
  have hden := (LayerProofs.disk_controls (w 0) hwdisk).1
  have hca : AnalyticAt ℂ (fun t => control (w t)) 0 :=
    (analyticAt_const.mul (analyticAt_const.add hwa)).div (analyticAt_const.sub hwa) hden
  have hcontrol : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] (fun t => control (w t)) := by
    filter_upwards [Γ.torus_dense 0,hΓu,hw] with t ht htu htw
    rw [htw,← htu]
    exact (control_layerMultiplier (Γ.u t) ht.2.2.1).symm
  have hU : Γ.u =ᶠ[𝓝 (0:ℂ)] (fun t => control (w t)) :=
    ((Γ.u_meromorphic (mem_univ (0:ℂ))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hca.meromorphicNFAt).mp hcontrol
  have hua : AnalyticAt ℂ Γ.u 0 := hca.congr hU.symm
  have hu0 : Γ.u 0 ≠ 0 := by
    rw [hU.eq_of_nhds]
    exact (LayerProofs.disk_controls (w 0) hwdisk).2.2.2
  have hui : Γ.u 0 ≠ -Complex.I := by
    rw [hU.eq_of_nhds]
    intro he
    have hn := control_add_I_ne_zero (w 0) hw1
    rw [he,neg_add_cancel] at hn
    exact hn rfl
  have hWne : Γ.w =ᶠ[𝓝[≠] (0:ℂ)] w := by
    filter_upwards [Γ.torus_dense 0,hΓu,hw] with t ht htu htw
    rw [Γ.multiplier t ht.2.2.2.1 ht.2.2.1,htu]
    exact htw.symm
  have hW : Γ.w =ᶠ[𝓝 (0:ℂ)] w :=
    ((Γ.w_meromorphic (mem_univ (0:ℂ))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hwa.meromorphicNFAt).mp hWne
  refine ⟨hua,hu0,hui,hwa.congr hW.symm,?_,?_⟩
  · rw [hW.eq_of_nhds]
    exact hwdisk
  · filter_upwards [hΓu,hΓz,conj_tendsto_punctured_zero.eventually hΓu,
      conj_tendsto_punctured_zero.eventually hΓz,hfixed] with t htu htz htuc htzc htf
    rw [htuc,htzc,htu,htz]
    exact htf

end HarperSquare.ProveWalk



