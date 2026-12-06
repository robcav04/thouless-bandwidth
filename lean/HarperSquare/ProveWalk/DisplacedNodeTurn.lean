import HarperSquare.ProveWalk.DisplacedTurn
import HarperSquare.ProveWalk.DisplacedImageRates
import HarperSquare.ProveWalk.NodeSubdivision

/-! Proposition 6.5, Step 2: the actual generic displaced
turn, with a common finite subdivision into node-image charts, its
endpoint permutation, and its unchanged summed elapsed time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma complexMomentum_add_turn (w : ℂ) :
    complexMomentum (w+((2*Real.pi:ℝ):ℂ)) = complexMomentum w := by
  unfold complexMomentum
  rw [show -Complex.I*(w+((2*Real.pi:ℝ):ℂ)) =
    -Complex.I*w-(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]

lemma BranchStrip.shifted_source_turn {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (h : ℝ) (hh : |h| < S.radius) (j : Fin f.q) :
    shiftedSource S j h (2*Real.pi) = shiftedSource S (C.monodromy j) h 0 := by
  have hn : ‖(h:ℂ)*Complex.I‖ < S.radius := by simpa using hh
  apply Prod.ext
  · change complexRapidity (((2*Real.pi:ℝ):ℂ)+h*Complex.I) =
      complexRapidity (((0:ℝ):ℂ)+h*Complex.I)
    rw [show (((2*Real.pi:ℝ):ℂ)+h*Complex.I) = h*Complex.I+((2*Real.pi:ℝ):ℂ) by ring]
    simp only [complexRapidity,complexMomentum_add_turn,Complex.ofReal_zero,zero_add]
  · change S.z j (((2*Real.pi:ℝ):ℂ)+h*Complex.I) =
      S.z (C.monodromy j) (((0:ℝ):ℂ)+h*Complex.I)
    simpa only [Complex.ofReal_zero,zero_add,add_zero,add_comm] using S.turn_z _ hn j

lemma shifted_source_mem_strip {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (h k : ℝ) (hh : |h| < S.radius)
    (hk : k ∈ Icc 0 (2*Real.pi)) :
    (k:ℂ)+h*Complex.I ∈ branchStripInterior S := by
  constructor
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    constructor <;> linarith [hk.1,hk.2]
  · simpa using hh

structure DisplacedNodeTurn (f : Flux) (x : ℝ) where
  branches : IncreasingBranches f (4*x)
  strip : BranchStrip branches
  height : ℝ
  height_pos : 0 < height
  height_lt : height < strip.radius
  pieces : ℕ
  subdivision : Fin (pieces+1) → ℝ
  node : Fin pieces → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ
  a : Fin pieces → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ
  b : Fin pieces → Fin f.q → Fin (2*f.q-1) → TimePair → ℂ
  first : subdivision 0 = 0
  last : subdivision ⟨pieces,Nat.lt_succ_self pieces⟩ = 2*Real.pi
  monotone : Monotone subdivision
  in_turn : ∀ i, subdivision i ∈ Icc 0 (2*Real.pi)
  packet : ∀ (i : Fin pieces) j k, k ∈ Icc (subdivision i.castSucc) (subdivision i.succ) →
    NodeImagePacket f (shiftedSource strip j height k) (node i j) (a i j) (b i j)
  source_turn : ∀ j, shiftedSource strip j height (2*Real.pi) =
    shiftedSource strip (branches.monodromy j) height 0
  summed_time : (∫ k in (0:ℝ)..2*Real.pi, ∑ j, strip.speed j ((k:ℂ)+height*Complex.I)) =
    ((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ)

lemma generic_displaced_node_turn (f : Flux) :
    ∃ bad : Finset ℂ, ∀ x : ℝ, (x:ℂ) ∉ bad →
      0 < |x| → |x| < 1 → Nonempty (DisplacedNodeTurn f x) := by
  obtain ⟨d,hd,hcert⟩ := node_image_packet_certificate f
  obtain ⟨bad,hbad⟩ := generic_displaced_turn f d hd
  refine ⟨bad,?_⟩
  intro x hx hx0 hx1
  have ht : |4*x| < 4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith
  obtain ⟨C⟩ := prop7_increasing_branches f (4*x) ht
  obtain ⟨S⟩ := exists_branchStrip C
  obtain ⟨h,hpos,hr,hgood,htime⟩ := hbad x hx (abs_pos.mp hx0) ht C S
  have hhr : |h| < S.radius := by rwa [abs_of_pos hpos]
  have hcont : ∀ j, ContinuousOn (shiftedSource S j h) (Icc 0 (2*Real.pi)) := by
    intro j k hk
    exact (S.shifted_velocity ht j h k (shifted_source_mem_strip S h k hhr hk)
      hpos.ne').continuousAt.continuousWithinAt
  have hpacket : ∀ j k, k ∈ Icc 0 (2*Real.pi) →
      ∃ η A B, NodeImagePacket f (shiftedSource S j h k) η A B := by
    intro j k hk
    have hp := hgood j k hk
    obtain ⟨η,A,B,U,hU,hpU,hpall⟩ := hcert _ ⟨hp.1,hp.2.1⟩ hp.2.2.2
    exact ⟨η,A,B,hpall _ hpU⟩
  obtain ⟨n,t,η,A,B,hfirst,hlast,hmono,htab,hpack⟩ :=
    node_packet_subdivision f 0 (2*Real.pi) (by positivity) (shiftedSource S · h) hcont hpacket
  exact ⟨⟨C,S,h,hpos,hr,n,t,η,A,B,hfirst,hlast,hmono,htab,hpack,
    S.shifted_source_turn h hhr,htime⟩⟩

end HarperSquare.ProveWalk
