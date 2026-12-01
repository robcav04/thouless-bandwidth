import HarperSquare.Core
import Mathlib.Topology.ShrinkingLemma

/-! Lemma 6.4(i), first step: shrink the finite chart cover without losing
coverage, with compact closures inside the original chart sources. -/
noncomputable section
open Set
namespace HarperSquare.ProveFlow

theorem compact_chart_shrinking {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (n : ℕ) (U : Fin n → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ p, ∃ i, p ∈ U i) :
    ∃ V : Fin n → Set X, (∀ p, ∃ i, p ∈ V i) ∧
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsCompact (closure (V i))) ∧
      (∀ i, closure (V i) ⊆ U i) := by
  have hUnion : ⋃ i, U i = univ := by
    ext p
    simp only [mem_iUnion,mem_univ,iff_true]
    exact hcover p
  obtain ⟨V,hV,hVo,hVU⟩ := exists_iUnion_eq_closure_subset hU
    (fun _ => Set.toFinite _) hUnion
  refine ⟨V,?_,hVo,fun _ => isClosed_closure.isCompact,hVU⟩
  intro p
  have hp : p ∈ ⋃ i, V i := by rw [hV]; trivial
  exact mem_iUnion.mp hp

end HarperSquare.ProveFlow
