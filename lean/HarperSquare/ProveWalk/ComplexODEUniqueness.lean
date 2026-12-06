import HarperSquare.PreprintFlow
import HarperSquare.ProveWalk.ComplexGerms
import Mathlib.Analysis.ODE.ExistUnique

/-! Proposition 7.3, Steps 2--3: uniqueness of the actual
holomorphic elapsed-time solutions. Local real ODE uniqueness and
the analytic identity principle give equality of complex germs. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma pair_deriv_comp_ofReal (F : ℂ → (ℂ × ℂ)) (v : (ℂ × ℂ)) (t : ℝ)
    (h : HasDerivAt F v (t:ℂ)) : HasDerivAt (fun s : ℝ => F (s:ℂ)) v t := by
  have h₁ : HasDerivAt (fun s : ℂ => (F s).1) v.1 (t:ℂ) := by
    simpa only [Function.comp_def] using!
      (hasFDerivAt_fst (𝕜 := ℂ) (p := F (t:ℂ))).comp_hasDerivAt (t:ℂ) h
  have h₂ : HasDerivAt (fun s : ℂ => (F s).2) v.2 (t:ℂ) := by
    simpa only [Function.comp_def] using!
      (hasFDerivAt_snd (𝕜 := ℂ) (p := F (t:ℂ))).comp_hasDerivAt (t:ℂ) h
  exact h₁.comp_ofReal.prodMk h₂.comp_ofReal

lemma analytic_pair_ode_unique (V : (ℂ × ℂ) → (ℂ × ℂ)) (F G : ℂ → (ℂ × ℂ))
    (hV : AnalyticAt ℂ V (F 0)) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFd : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt F (V (F t)) t)
    (hGd : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt G (V (G t)) t)
    (hinit : F 0 = G 0) : F =ᶠ[𝓝 (0:ℂ)] G := by
  obtain ⟨K,U,hU,hLip⟩ :=
    (show ContDiffAt ℂ 1 V (F 0) from hV.contDiffAt).exists_lipschitzOnWith
  have hFmem : ∀ᶠ t : ℂ in 𝓝 0, F t ∈ U := hF.continuousAt.preimage_mem_nhds hU
  have hGU : U ∈ 𝓝 (G 0) := by rw [← hinit]; exact hU
  have hGmem : ∀ᶠ t : ℂ in 𝓝 0, G t ∈ U := hG.continuousAt.preimage_mem_nhds hGU
  have hreal : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hFR : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => F (s:ℂ)) (V (F (t:ℂ))) t ∧ F (t:ℂ) ∈ U := by
    filter_upwards [hreal.eventually (hFd.and hFmem)] with t ht
    exact ⟨pair_deriv_comp_ofReal F _ t ht.1,ht.2⟩
  have hGR : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => G (s:ℂ)) (V (G (t:ℂ))) t ∧ G (t:ℂ) ∈ U := by
    filter_upwards [hreal.eventually (hGd.and hGmem)] with t ht
    exact ⟨pair_deriv_comp_ofReal G _ t ht.1,ht.2⟩
  have heq : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 (0:ℝ)] (fun t : ℝ => G (t:ℂ)) :=
    ODE_solution_unique_of_eventually (v := fun _ : ℝ => V) (s := fun _ => U)
      (Eventually.of_forall (fun _ => hLip)) hFR hGR (by simpa only [Complex.ofReal_zero] using hinit)
  apply (hF.frequently_eq_iff_eventually_eq hG).mp
  simpa only [Complex.ofReal_zero] using (ofReal_tendsto_punctured 0).frequently
    ((heq.filter_mono nhdsWithin_le_nhds).frequently)

end HarperSquare.ProveWalk

