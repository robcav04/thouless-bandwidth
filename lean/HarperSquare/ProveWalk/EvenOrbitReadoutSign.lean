import HarperSquare.ProveWalk.EvenFixedOrbit
import HarperSquare.ProveWalk.RealDiskSign
import HarperSquare.ProveWalk.RealDiskHeightDifference

/-! Proposition 7.3 Step 3, final sign comparison:
every even fixed orbit has the sign of the same stopped-height
difference. Comparing with the sign-selected orbit in Step 1 then
gives the sign of chi*x for every regular fixed point. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma even_fixed_readout_sign {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hq : Even f.q) (hx : 0 < |x|) (T : ℝ) (hT : 0 < T)
    (hc : Continuous (fun v : ℝ => Γ.w v)) (hwa : ∀ v : ℝ, AnalyticAt ℂ Γ.w v)
    (hd : ∀ v : ℝ, ‖Γ.w v‖ < 1)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t))
    (hheights : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+Γ.w v)/(1-Γ.w v)) = (g f x:ℂ) ∧
      (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-Γ.w v)/(1+Γ.w v)) = (g f (-x):ℂ)) :
    ∀ v : ℝ, realSign (Γ.w v).re = realSign (g f x-g f (-x)) := by
  let r : ℝ → ℝ := fun v => (Γ.w v).re
  have him := (fixed_multiplier_axes Γ hfixed).2 hq
  have hr (v : ℝ) : Γ.w v = (r v:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him v
  have hcR : Continuous r := Complex.continuous_re.comp hc
  have hdR (v : ℝ) : |r v| < 1 := by
    have hv := hd v
    rw [hr,Complex.norm_real,Real.norm_eq_abs] at hv
    exact hv
  have hnon := even_fixed_multiplier_nonzero Γ hq hx hwa hfixed
  have hnR (v : ℝ) : r v ≠ 0 := by
    intro hv
    apply hnon v
    rw [hr,hv,Complex.ofReal_zero]
  have hplus : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+(r v:ℂ))/(1-(r v:ℂ))) = (g f x:ℂ) := by
    simpa only [hr] using hheights.1
  have hminus : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-(r v:ℂ))/(1+(r v:ℂ))) = (g f (-x):ℂ) := by
    simpa only [hr] using hheights.2
  have hdiff := real_disk_height_difference r hcR T hdR (g f x) (g f (-x)) hplus hminus
  have hsign := real_disk_readout_sign r hcR T hT hdR hnR
  rw [hdiff] at hsign
  exact hsign

end HarperSquare.ProveWalk
