import HarperSquare.Core
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Sequences

/-! Preservation of closed coordinate sets in Lemma 6.4(i). -/
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace HarperSquare.ProveFlow

/-- The local uniqueness step used when shrinking the charts in Lemma 6.4(i). -/
theorem local_real_ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : E → E) (f g : ℝ → E) (s : ℝ)
    (hV : AnalyticAt ℂ V (f s))
    (hf : ∀ᶠ t in 𝓝 s, HasDerivAt f (V (f t)) t)
    (hg : ∀ᶠ t in 𝓝 s, HasDerivAt g (V (g t)) t)
    (heq : f s = g s) : f =ᶠ[𝓝 s] g := by
  obtain ⟨K,S,hS,hL⟩ := (hV.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hfr := (hf.self_of_nhds).continuousAt.tendsto.eventually hS
  have hgr := (hg.self_of_nhds).continuousAt.tendsto.eventually (heq ▸ hS)
  exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => S)
    (Eventually.of_forall fun _ => hL) (hf.and hfr) (hg.and hgr) heq

/-- A closed set carrying local solution germs is preserved by any ambient
solution. This is the preservation/uniqueness step in the uniform chart disk
construction of Lemma 6.4(i). -/
theorem closed_set_ode_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : E → E) (K : Set E) (hK : IsClosed K)
    (hlocal : ∀ p ∈ K, ∃ c : ℝ → E, c 0 = p ∧
      ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K ∧ HasDerivAt c (V (c t)) t)
    (y : ℝ → E) (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I)
    (hy : ∀ t ∈ I, HasDerivAt y (V (y t)) t)
    (hV : ∀ t ∈ I, AnalyticAt ℂ V (y t))
    (s : ℝ) (hs : s ∈ I) (hys : y s ∈ K) : ∀ t ∈ I, y t ∈ K := by
  let T : Set ℝ := {t | t ∈ I ∧ y t ∈ K}
  have hopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨c,hc0,hc⟩ := hlocal (y t) ht.2
    have hshift (r : ℝ) (hr : r+t ∈ I) :
        HasDerivAt (fun a : ℝ => y (a+t)) (V (y (r+t))) r := by
      simpa only [id_eq,one_smul,Function.comp_def] using (hy (r+t) hr).scomp
        (h := fun a : ℝ => a+t) r ((hasDerivAt_id r).add_const t)
    have hnear : ∀ᶠ r in 𝓝 (0:ℝ), r+t ∈ I := by
      exact ((continuous_id.add continuous_const).continuousAt.tendsto.eventually
        (by simpa using hI.mem_nhds ht.1))
    have huniq := local_real_ode_unique V (fun r => y (r+t)) c 0
      (by simpa using hV t ht.1) (hnear.mono fun r hr => hshift r hr)
      (hc.mono fun r hr => hr.2) (by simpa using hc0.symm)
    have hmem : ∀ᶠ r in 𝓝 (0:ℝ), y (r+t) ∈ K := by
      filter_upwards [huniq,hc] with r hr hc
      rw [hr]
      exact hc.1
    have hsub : Tendsto (fun r : ℝ => r-t) (𝓝 t) (𝓝 (0:ℝ)) := by
      simpa using (show Continuous (fun r : ℝ => r-t) from continuous_id.sub continuous_const).continuousAt.tendsto (x := t)
    filter_upwards [hI.mem_nhds ht.1,hsub.eventually hmem] with r hr hkr
    exact ⟨hr,by simpa using hkr⟩
  have hclosure : closure T ∩ I ⊆ T := by
    intro t ht
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp ht.1
    refine ⟨ht.2,?_⟩
    exact hK.mem_of_tendsto ((hy t ht.2).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => (hu n).2)
  have hnonempty : (I ∩ T).Nonempty := ⟨s,hs,hs,hys⟩
  have hall := hIc.subset_of_closure_inter_subset hopen hnonempty hclosure
  intro t ht
  exact (hall ht).2


end HarperSquare.ProveFlow
