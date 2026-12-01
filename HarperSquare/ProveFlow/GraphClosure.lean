import HarperSquare.Core
import Mathlib.Topology.Separation.Hausdorff

/-! Chart reconstruction on the compact graph closure used in Proposition
7.2, Steps 1–3. Continuous coordinate identities persist at limiting states. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

theorem reconstruction_on_closure {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space C] (S U : Set A) (hU : IsOpen U)
    (f : A → B) (g : B → C) (h : A → C)
    (heq : ∀ q ∈ S, q ∈ U → h q = g (f q))
    (p : A) (hp : p ∈ closure S) (hpU : p ∈ U)
    (hf : ContinuousAt f p) (hg : ContinuousAt g (f p)) (hh : ContinuousAt h p) : h p = g (f p) := by
  letI : NeBot (𝓝[S] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hevent : h =ᶠ[𝓝[S] p] (g ∘ f) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
    exact heq q hq hqU
  exact tendsto_nhds_unique hh.continuousWithinAt.tendsto
    ((hg.comp hf).continuousWithinAt.tendsto.congr' hevent.symm)

/-- A continuous reconstruction in the ambient compact product verifies
that a limiting-state coordinate map is an embedding. -/
theorem embedding_of_reconstruction {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] (ι : X → A) (hι : Topology.IsEmbedding ι)
    (f : X → B) (g : B → A) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ p, g (f p) = ι p) : Topology.IsEmbedding f := by
  have he : g ∘ f = ι := funext hgf
  exact Topology.IsEmbedding.of_comp hf hg (he.symm ▸ hι)

end HarperSquare.ProveFlow
