import HarperSquare.PreprintFlow
import Mathlib.Topology.Connected.Clopen

/-! Proposition 6.5, Step 3: a nowhere stationary complex
flow on the connected one-site curve reaches every point from one
chosen physical point. Local time coordinates make every orbit open;
connectedness then supplies the connector times for all image vertices. -/
set_option autoImplicit false
noncomputable section
open Set
namespace HarperSquare.ProveWalk

lemma flow_reach_reverse {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (p q : X) (t : ℂ)
    (h : Φ.act t p = q) : Φ.act (-t) q = p := by
  rw [← h,← Φ.add,neg_add_cancel,Φ.zero]

lemma flow_orbits_disjoint_or_equal {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (p q r : X)
    (hp : r ∈ range (fun t => Φ.act t p))
    (hq : r ∈ range (fun t => Φ.act t q)) : q ∈ range (fun t => Φ.act t p) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  change Φ.act s p = r at hs
  change Φ.act t q = r at ht
  refine ⟨-t+s,?_⟩
  change Φ.act (-t+s) p = q
  rw [Φ.add,hs,flow_reach_reverse Φ q r t ht]

lemma flow_transitive_of_open_orbits {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (Φ : Preprint.GlobalComplexFlow X)
    (hopen : ∀ p, IsOpen (range (fun t => Φ.act t p))) (p q : X) :
    ∃ t : ℂ, Φ.act t p = q := by
  let O : Set X := range (fun t => Φ.act t p)
  have hcomp : IsOpen Oᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have hsub : range (fun t => Φ.act t r) ⊆ Oᶜ := by
      intro s hs hsp
      exact hr (flow_orbits_disjoint_or_equal Φ p r s hsp hs)
    exact Filter.mem_of_superset ((hopen r).mem_nhds ⟨0,Φ.zero r⟩) hsub
  have hall : O = univ := (show IsClopen O from ⟨isOpen_compl_iff.mp hcomp,hopen p⟩).eq_univ
    ⟨p,0,Φ.zero p⟩
  have hq : q ∈ O := by rw [hall]; trivial
  exact hq

end HarperSquare.ProveWalk
