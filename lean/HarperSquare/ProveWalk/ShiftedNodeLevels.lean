import HarperSquare.ProveWalk.ShiftedReadouts
import HarperSquare.ProveWalk.NodeNeighborhoods

/-! Proposition 6.5, Step 2: the actual displaced source
and every local node image remain on the fixed level in a neighborhood
of each path point. Both square-root signs retain the same packet
and multiplicities. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma BranchStrip.shifted_level_eventually {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0) :
    ∀ᶠ s in 𝓝 k, (shiftedSource S j h s).1 ≠ 0 ∧ (shiftedSource S j h s).2 ≠ 0 ∧
      D f (shiftedSource S j h s).1 (shiftedSource S j h s).2 = (4*x:ℂ) := by
  have hc : ContinuousAt (fun s : ℝ => (s:ℂ)+h*Complex.I) k := by fun_prop
  filter_upwards [hc.preimage_mem_nhds ((branchStripInterior_open S).mem_nhds hw)] with s hs
  have him : (((s:ℂ)+h*Complex.I)).im ≠ 0 := by simpa using hh
  exact ⟨complexRapidity_ne_zero _ him,S.z_ne_zero ht j _ hs,S.complex_level ht j _ hs him⟩

lemma shifted_node_level_eventually {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1)) :
    ∀ᶠ s in 𝓝 k,
      squareLevel (A i (shiftedSource S j h s),B i (shiftedSource S j h s)) = (x:ℂ) ∧
      A i (shiftedSource S j h s) ≠ 0 ∧ B i (shiftedSource S j h s) ≠ 0 := by
  let p := shiftedSource S j h k
  have hγ : Tendsto (shiftedSource S j h) (𝓝 k) (𝓝 p) :=
    (S.shifted_analytic j h k hw hh).continuousAt.tendsto
  have he := node_wrap_level_eventual f p hpacket.1 η hpacket.2.1 A B hpacket.2.2 i
  have ha := (hpacket.2.2 i).1.continuousAt.eventually_ne (hpacket.2.2 i).2.2.1
  have hb := (hpacket.2.2 i).2.1.continuousAt.eventually_ne (hpacket.2.2 i).2.2.2.1
  filter_upwards [hγ.eventually he,hγ.eventually ha,hγ.eventually hb,
    S.shifted_level_eventually ht j h k hw hh] with s he ha hb hs
  refine ⟨?_,ha,hb⟩
  calc
    _ = D f (shiftedSource S j h s).1 (shiftedSource S j h s).2/4 := he
    _ = (x:ℂ) := by rw [hs.2.2]; push_cast; ring

lemma node_image_packet_neg (f : Flux) (p : TimePair)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ) (h : NodeImagePacket f p η A B) :
    NodeImagePacket f p η (fun i s => -A i s) (fun i s => -B i s) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i
  refine ⟨(h.2.2 i).1.neg,(h.2.2 i).2.1.neg,neg_ne_zero.mpr (h.2.2 i).2.2.1,
    neg_ne_zero.mpr (h.2.2 i).2.2.2.1,?_⟩
  filter_upwards [(h.2.2 i).2.2.2.2] with s hs
  constructor
  · calc
      (-A i s)*(-B i s) = A i s*B i s := by ring
      _ = (η i s)^f.q := hs.1
  · simpa only [div_eq_mul_inv,inv_neg,neg_mul_neg] using hs.2

end HarperSquare.ProveWalk
