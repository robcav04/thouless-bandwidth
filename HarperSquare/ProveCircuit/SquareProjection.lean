import HarperSquare.ProveCircuit.SquareDefinitions
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Topology
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- The finite two-sheeted projection used in Lemma 6.4(ii). -/
abbrev projection (x : ℝ) (p : Patch x) : ℂ := p.val.1

lemma quartic_continuous (x : ℝ) : Continuous (quartic x) := by fun_prop

lemma square_root_sq (z : ℂ) : (Complex.sqrt z)^2 = z :=
  Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)

lemma patch_isClosed (x : ℝ) : IsClosed (Patch x : Set Pair) :=
  isClosed_eq (continuous_snd.pow 2) ((quartic_continuous x).comp continuous_fst)

/-- Over a compact part of the u-plane the equation R²=Q(u) bounds R.
This is the finite-sheet compactness assertion in Lemma 6.4(ii). -/
lemma projection_proper (x : ℝ) : IsProperMap (projection x) := by
  have hπ : Continuous (projection x) := continuous_fst.comp continuous_subtype_val
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hπ, ?_⟩
  intro K hK
  obtain ⟨M,hM,hbound⟩ := (hK.image (quartic_continuous x)).isBounded.exists_pos_norm_le
  let C : Set Pair := {p | p.1 ∈ K ∧ p ∈ Patch x}
  have hC : IsClosed C := (hK.isClosed.preimage continuous_fst).inter (patch_isClosed x)
  have hsub : C ⊆ K ×ˢ Metric.closedBall (0:ℂ) (M+1) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have he : ‖p.2‖^2 = ‖quartic x p.1‖ := by rw [← norm_pow, hp.2]
    have hb := hbound (quartic x p.1) ⟨p.1,hp.1,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg p.2]
  have hcomp : IsCompact C :=
    (hK.prod (isCompact_closedBall (0:ℂ) (M+1))).of_isClosed_subset hC hsub
  rw [Subtype.isCompact_iff]
  convert hcomp using 1
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,a.property⟩
  · rintro ⟨hk,hp⟩
    exact ⟨⟨p,hp⟩,hk,rfl⟩

/-- Each point of either sheet has a section continuous at its base point.
Away from branching use a normalised local square root; at R=0, the
principal root is continuous at zero. This spells out the sheet charts. -/
lemma projection_section (x : ℝ) (p : Patch x) :
    ∃ s : ℂ → Patch x, s p.val.1 = p ∧ ContinuousAt s p.val.1 ∧
      ∀ u, projection x (s u) = u := by
  have hp : p.val.2^2 = quartic x p.val.1 := p.property
  by_cases hR : p.val.2 = 0
  · have hQ : quartic x p.val.1 = 0 := by simpa [hR] using hp.symm
    let s : ℂ → Patch x := fun u => ⟨(u,Complex.sqrt (quartic x u)), square_root_sq _⟩
    refine ⟨s, ?_, ?_, fun _ => rfl⟩
    · apply Subtype.ext
      exact Prod.ext rfl (by simp [s,hQ,hR])
    · apply tendsto_subtype_rng.mpr
      have hsqrt : ContinuousAt Complex.sqrt (quartic x p.val.1) :=
        Complex.continuousAt_sqrt (Or.inl (by rw [hQ]; norm_num))
      exact continuousAt_id.prodMk (hsqrt.comp (quartic_continuous x).continuousAt)
  · have hQ : quartic x p.val.1 ≠ 0 := by rw [← hp]; exact pow_ne_zero 2 hR
    let A : ℂ → ℂ := fun u => p.val.2*Complex.sqrt (quartic x u/quartic x p.val.1)
    have hA (u : ℂ) : (A u)^2 = quartic x u := by
      dsimp [A]
      rw [mul_pow, hp, square_root_sq]
      calc
        _ = quartic x u*(quartic x p.val.1/quartic x p.val.1) := by ring
        _ = _ := by rw [div_self hQ,mul_one]
    let s : ℂ → Patch x := fun u => ⟨(u,A u), hA u⟩
    refine ⟨s, ?_, ?_, fun _ => rfl⟩
    · apply Subtype.ext
      exact Prod.ext rfl (by simp [s,A,div_self hQ])
    · apply tendsto_subtype_rng.mpr
      apply continuousAt_id.prodMk
      apply continuousAt_const.mul
      apply ContinuousAt.comp (g := Complex.sqrt)
      · apply Complex.continuousAt_sqrt
        left
        simp [div_self hQ]
      · exact (quartic_continuous x).continuousAt.div continuousAt_const hQ

lemma projection_open (x : ℝ) : IsOpenMap (projection x) := by
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨p,hp,rfl⟩
  obtain ⟨s,hsp,hsc,hsi⟩ := projection_section x p
  have hOn : ∀ᶠ a in 𝓝 p, a ∈ O := hO.mem_nhds hp
  have hs : ∀ᶠ u in 𝓝 p.val.1, s u ∈ O :=
    hsc.tendsto.eventually (by rw [hsp]; exact hOn)
  filter_upwards [hs] with u hu
  exact ⟨s u,hu,hsi u⟩

lemma quartic_has_zero (x : ℝ) : ∃ u : ℂ, quartic x u = 0 := by
  let s := Complex.sqrt ((x:ℂ)^2-1)
  have hs : s^2 = (x:ℂ)^2-1 := square_root_sq _
  refine ⟨(x:ℂ)+s, ?_⟩
  have h : 1+((x:ℂ)+s)^2 = 2*(x:ℂ)*((x:ℂ)+s) := by linear_combination hs
  dsimp [quartic]
  rw [h]
  ring

/-- Lemma 6.4(ii), 'joining the two sheets': a separation would have
both parts project openly and closedly onto the connected sphere chart.
At a zero of Q the fibre has just one point, so both parts cannot occur.
The nonsingularity at all branch points is proved in SquareLocal. -/
lemma patch_preconnected (x : ℝ) : PreconnectedSpace (Patch x) := by
  apply preconnectedSpace_iff_clopen.mpr
  intro A hA
  have hclosed := (projection_proper x).isClosedMap
  have hopen := projection_open x
  have him (S : Set (Patch x)) (hS : IsClopen S) :
      projection x '' S = ∅ ∨ projection x '' S = univ :=
    isClopen_iff.mp ⟨hclosed S hS.isClosed, hopen S hS.isOpen⟩
  rcases him A hA with he | ha
  · exact Or.inl (Set.image_eq_empty.mp he)
  · rcases him Aᶜ hA.compl with he | hb
    · right
      simpa only [compl_empty, compl_compl] using
        congrArg (fun S : Set (Patch x) => Sᶜ) (Set.image_eq_empty.mp he)
    · obtain ⟨u,hu⟩ := quartic_has_zero x
      have huniq (p : Patch x) (hp : projection x p = u) : p.val.2 = 0 := by
        have he : p.val.2^2 = quartic x p.val.1 := p.property
        change p.val.1 = u at hp
        rw [hp,hu] at he
        exact eq_zero_of_pow_eq_zero he
      obtain ⟨a,haA,haU⟩ := show u ∈ projection x '' A from ha ▸ mem_univ u
      obtain ⟨b,hbA,hbU⟩ := show u ∈ projection x '' Aᶜ from hb ▸ mem_univ u
      have he : a = b := Subtype.ext (Prod.ext (haU.trans hbU.symm)
        ((huniq a haU).trans (huniq b hbU).symm))
      exact False.elim (hbA (he ▸ haA))

end HarperSquare.ProveCircuit



