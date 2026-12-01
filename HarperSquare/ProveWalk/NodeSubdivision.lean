import HarperSquare.ProveWalk.NodeNeighborhoods

/-! Proposition 6.5, Step 2: compactness of the displaced
momentum turn gives one finite subdivision for all source branches.
Each piece lies in actual analytic node and square-root charts. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma finite_interval_chart_subdivision {κ : Type*} {a b : ℝ} (hab : a ≤ b)
    (U : κ → Set (Icc a b)) (hU : ∀ c, IsOpen (U c))
    (hcover : ∀ s, ∃ c, s ∈ U c) :
    ∃ n : ℕ, ∃ t : Fin (n+1) → ℝ, ∃ c : Fin n → κ,
      t 0 = a ∧ t ⟨n,Nat.lt_succ_self n⟩ = b ∧ Monotone t ∧
      (∀ j, t j ∈ Icc a b) ∧
      ∀ j s, s ∈ Icc (t j.castSucc) (t j.succ) →
        ∃ hs : s ∈ Icc a b, (⟨s,hs⟩ : Icc a b) ∈ U (c j) := by
  classical
  have hc : univ ⊆ ⋃ c, U c := by
    intro s _
    obtain ⟨c,hc⟩ := hcover s
    exact mem_iUnion.mpr ⟨c,hc⟩
  obtain ⟨v,hv0,hmono,⟨m,hm⟩,hpieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hU hc
  choose c hc using hpieces
  refine ⟨m,fun j => (v j.val).val,fun j => c j.val,?_,?_,?_,?_,?_⟩
  · exact hv0
  · exact hm m le_rfl
  · intro i j hij
    exact hmono hij
  · intro j
    exact (v j.val).property
  · intro j s hs
    have hsab : s ∈ Icc a b := ⟨(v j.val).property.1.trans hs.1,
      hs.2.trans (v (j.val+1)).property.2⟩
    exact ⟨hsab,hc j.val hs⟩

lemma node_packet_subdivision (f : Flux) (a b : ℝ) (hab : a ≤ b)
    (γ : Fin f.q → ℝ → TimePair)
    (hγ : ∀ j, ContinuousOn (γ j) (Icc a b))
    (hloc : ∀ j s, s ∈ Icc a b →
      ∃ η A B : Fin (2*f.q-1) → TimePair → ℂ,
        NodeImagePacket f (γ j s) η A B) :
    ∃ n : ℕ, ∃ t : Fin (n+1) → ℝ,
      ∃ η A B : Fin n → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ,
      t 0 = a ∧ t ⟨n,Nat.lt_succ_self n⟩ = b ∧ Monotone t ∧
      (∀ i, t i ∈ Icc a b) ∧
      ∀ i j s, s ∈ Icc (t i.castSucc) (t i.succ) →
        NodeImagePacket f (γ j s) (η i j) (A i j) (B i j) := by
  classical
  have hlocal (s : Icc a b) (j : Fin f.q) :
      ∃ η A B : Fin (2*f.q-1) → TimePair → ℂ, ∃ U : Set TimePair,
        IsOpen U ∧ γ j s ∈ U ∧ ∀ p ∈ U, NodeImagePacket f p η A B := by
    obtain ⟨η,A,B,h⟩ := hloc j s s.property
    obtain ⟨U,hU,hp,hpacket⟩ := node_image_packet_neighborhood f (γ j s) η A B h
    exact ⟨η,A,B,U,hU,hp,hpacket⟩
  choose η A B U hU hp hpacket using hlocal
  let V : Icc a b → Set (Icc a b) := fun s =>
    ⋂ j : Fin f.q, (fun t : Icc a b => γ j t) ⁻¹' U s j
  have hV : ∀ s, IsOpen (V s) := by
    intro s
    exact isOpen_iInter_of_finite (fun j => (hU s j).preimage
      (continuousOn_iff_continuous_restrict.mp (hγ j)))
  have hcover : ∀ s, ∃ c, s ∈ V c := by
    intro s
    exact ⟨s,mem_iInter.mpr (fun j => hp s j)⟩
  obtain ⟨n,t,c,ht0,htn,htmono,htab,ht⟩ :=
    finite_interval_chart_subdivision hab V hV hcover
  refine ⟨n,t,(fun i => η (c i)),(fun i => A (c i)),(fun i => B (c i)),
    ht0,htn,htmono,htab,?_⟩
  intro i j s hs
  obtain ⟨hsab,hsc⟩ := ht i s hs
  exact hpacket (c i) j (γ j s) (mem_iInter.mp hsc j)

end HarperSquare.ProveWalk
