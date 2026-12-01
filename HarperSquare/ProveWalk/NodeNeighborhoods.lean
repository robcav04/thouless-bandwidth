import HarperSquare.ProveWalk.NodeWrapCharts
import Mathlib.Topology.UnitInterval

/-! Proposition 6.5, Step 2: shrink each analytic node-image
chart to an open neighborhood where all of its equations and regularity
properties hold. Compact path subdivision can then use these neighborhoods. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

def NodeImagePacket (f : Flux) (p : TimePair)
    (η a b : Fin (2*f.q-1) → TimePair → ℂ) : Prop :=
  (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ Preprint.NodeCharts f p η ∧
    ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧ a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s))

lemma node_image_packet_eventually (f : Flux) (p : TimePair)
    (η a b : Fin (2*f.q-1) → TimePair → ℂ)
    (h : NodeImagePacket f p η a b) : ∀ᶠ s in 𝓝 p, NodeImagePacket f s η a b := by
  have hroots : ∀ᶠ s in 𝓝 p, ∀ j, AnalyticAt ℂ (η j) s ∧ η j s ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro j
    exact (h.2.1.1 j).1.eventually_analyticAt.and
      ((h.2.1.1 j).1.continuousAt.eventually_ne (h.2.1.1 j).2)
  have hwraps : ∀ᶠ s in 𝓝 p, ∀ j,
      AnalyticAt ℂ (a j) s ∧ AnalyticAt ℂ (b j) s ∧ a j s ≠ 0 ∧ b j s ≠ 0 ∧
        (∀ᶠ t in 𝓝 s, a j t*b j t = (η j t)^f.q ∧
          b j t/a j t = Preprint.axialGain f t.1 t.2 (η j t)) := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(h.2.2 j).1.eventually_analyticAt,
      (h.2.2 j).2.1.eventually_analyticAt,
      (h.2.2 j).1.continuousAt.eventually_ne (h.2.2 j).2.2.1,
      (h.2.2 j).2.1.continuousAt.eventually_ne (h.2.2 j).2.2.2.1,
      eventually_eventually_nhds.mpr (h.2.2 j).2.2.2.2] with s ha hb ha0 hb0 he
    exact ⟨ha,hb,ha0,hb0,he⟩
  filter_upwards [continuous_fst.continuousAt.eventually_ne h.1.1,
    continuous_snd.continuousAt.eventually_ne h.1.2,hroots,
    eventually_eventually_nhds.mpr h.2.1.2,hwraps] with s hs1 hs2 hr hf hw
  exact ⟨⟨hs1,hs2⟩,⟨hr,hf⟩,hw⟩

lemma node_image_packet_neighborhood (f : Flux) (p : TimePair)
    (η a b : Fin (2*f.q-1) → TimePair → ℂ) (h : NodeImagePacket f p η a b) :
    ∃ U : Set TimePair, IsOpen U ∧ p ∈ U ∧ ∀ s ∈ U, NodeImagePacket f s η a b := by
  let U := interior {s | NodeImagePacket f s η a b}
  refine ⟨U,isOpen_interior,?_,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (node_image_packet_eventually f p η a b h)
  · intro s hs
    exact (show interior {t | NodeImagePacket f t η a b} ⊆
      {t | NodeImagePacket f t η a b} from interior_subset) hs

lemma node_image_packet_certificate (f : Flux) :
    ∃ d : AxialParameters, d ≠ 0 ∧ ∀ p : TimePair, (p.1 ≠ 0 ∧ p.2 ≠ 0) →
      axialParameterValue d (axialCoordinates p) ≠ 0 →
      ∃ η a b : Fin (2*f.q-1) → TimePair → ℂ, ∃ U : Set TimePair,
        IsOpen U ∧ p ∈ U ∧ ∀ s ∈ U, NodeImagePacket f s η a b := by
  obtain ⟨d,hd,hcert⟩ := node_chart_certificate f
  refine ⟨d,hd,?_⟩
  intro p hp hv
  obtain ⟨η,hη⟩ := hcert p hp hv
  obtain ⟨a,b,hab⟩ := node_square_root_charts f p hp η hη
  obtain ⟨U,hU,hpU,hpacket⟩ := node_image_packet_neighborhood f p η a b ⟨hp,hη,hab⟩
  exact ⟨η,a,b,U,hU,hpU,hpacket⟩

end HarperSquare.ProveWalk
