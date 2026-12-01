import HarperSquare.ProveWalk.UnitPhysicalLines
import HarperSquare.ProveWalk.MeromorphicDiskRegion
import HarperSquare.ProveWalk.ComplexGerms

/-! Proposition 7.3 Step 2: a real orbit starting inside
the disk cannot meet a physical real-time orbit. Nonconstancy on its
period interval follows from the analytic identity principle. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma orbit_real_disk {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (ha0 : AnalyticAt ℂ Γ.w 0) (hd0 : ‖Γ.w 0‖ < 1) :
    ∀ v : ℝ, AnalyticAt ℂ Γ.w v ∧ ‖Γ.w v‖ < 1 := by
  let S : Set ℂ := range (fun v : ℝ => (v:ℂ))
  have hS : IsPreconnected S := by
    simpa only [image_univ] using (isPreconnected_univ : IsPreconnected (univ : Set ℝ)).image
      (fun v : ℝ => (v:ℂ)) Complex.continuous_ofReal.continuousOn
  have h0S : (0:ℂ) ∈ S := ⟨0,Complex.ofReal_zero⟩
  have hno : ∀ t ∈ S, ‖Γ.w t‖ ≠ 1 := by
    rintro t ⟨v,rfl⟩ ht
    have h := unit_time_physical_line C Γ hx (v:ℂ) ht (-v)
    simp only [Complex.ofReal_neg,add_neg_cancel] at h
    exact (ne_of_lt hd0) h
  intro v
  exact meromorphic_disk_on_preconnected Γ.w Γ.w_meromorphic S hS 0 h0S ha0 hd0 hno v ⟨v,rfl⟩

lemma orbit_varies_on_period {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T : ℝ) (hT : 0 < T) (ha : ∀ v : ℝ, AnalyticAt ℂ Γ.w v) :
    ∃ a ∈ Icc 0 T, ∃ b ∈ Icc 0 T, Γ.w a ≠ Γ.w b := by
  by_contra! hn
  let m : ℝ := T/2
  have hm : m ∈ Ioo 0 T := by dsimp [m]; constructor <;> linarith
  have heR : (fun r : ℝ => Γ.w (r:ℂ)) =ᶠ[𝓝 m] (fun _ => Γ.w (m:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with r hr
    exact hn r ⟨hr.1.le,hr.2.le⟩ m ⟨hm.1.le,hm.2.le⟩
  have hfreq : ∃ᶠ t in 𝓝[≠] (m:ℂ), Γ.w t = Γ.w (m:ℂ) :=
    (ofReal_tendsto_punctured m).frequently ((heR.filter_mono nhdsWithin_le_nhds).frequently)
  have heC : Γ.w =ᶠ[𝓝 (m:ℂ)] (fun _ => Γ.w (m:ℂ)) :=
    ((ha m).frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  have hEq := meromorphic_nf_eq_of_germ_at Γ.w (fun _ => Γ.w (m:ℂ)) Γ.w_meromorphic
    (fun {_} _ => analyticAt_const.meromorphicNFAt) (m:ℂ) (heC.filter_mono nhdsWithin_le_nhds)
  exact Γ.nonconstant ⟨Γ.w (m:ℂ),fun t => congrFun hEq t⟩

end HarperSquare.ProveWalk
