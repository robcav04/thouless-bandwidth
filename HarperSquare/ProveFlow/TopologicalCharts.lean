import HarperSquare.ProveFlow.CompactCharts
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

/-- The compact chart shrinkings in Lemma 6.4(i) make the embedded level set
closed inside a smaller ambient neighbourhood. -/
theorem embedding_locally_closed_near {Y E : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace E] [T2Space E]
    (f : Y → E) (hf : Topology.IsEmbedding f) (p : Y) :
    ∃ U : Set E, IsOpen U ∧ f p ∈ U ∧ closure (range f) ∩ U ⊆ range f := by
  obtain ⟨K,hK,hpK,_⟩ := exists_compact_subset (X := Y) isOpen_univ (mem_univ p)
  obtain ⟨U,hU,hfU⟩ := hf.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  have hpU : f p ∈ U := by change p ∈ f ⁻¹' U; rw [hfU]; exact hpK
  have hC : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
  refine ⟨U,hU,hpU,?_⟩
  intro y hy
  have hyC : y ∈ f '' K := by
    by_contra hn
    have hnonempty := mem_closure_iff.mp hy.1 (U ∩ (f '' K)ᶜ)
      (hU.inter hC.isOpen_compl) ⟨hy.2,hn⟩
    obtain ⟨z,⟨hzU,hzC⟩,hz⟩ := hnonempty
    obtain ⟨q,rfl⟩ := hz
    have hq : q ∈ interior K := by rw [← hfU]; exact hzU
    exact hzC ⟨q,interior_subset hq,rfl⟩
  exact image_subset_range f K hyC

end HarperSquare.ProveFlow
