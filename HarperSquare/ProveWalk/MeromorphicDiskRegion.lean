import HarperSquare.ProveWalk.MeromorphicDiskCrossing

/-! Proposition 7.3 Step 2: on a connected region avoiding
physical points, the meromorphic multiplier that starts inside the disk
stays there. A pole cannot be approached through bounded disk values. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_disk_on_preconnected (w : ℂ → ℂ) (hw : MeromorphicNFOn w univ)
    (S : Set ℂ) (hS : IsPreconnected S) (a : ℂ) (haS : a ∈ S)
    (haa : AnalyticAt ℂ w a) (had : ‖w a‖ < 1)
    (hno : ∀ t ∈ S, ‖w t‖ ≠ 1) : ∀ t ∈ S, AnalyticAt ℂ w t ∧ ‖w t‖ < 1 := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let U : Set S := {t | AnalyticAt ℂ w t.val ∧ ‖w t.val‖ < 1}
  have hopen : IsOpen {t : ℂ | AnalyticAt ℂ w t ∧ ‖w t‖ < 1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact ht.1.eventually_analyticAt.and
      (ht.1.continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds ht.2))
  have hUopen : IsOpen U := hopen.preimage continuous_subtype_val
  have hUclosed : IsClosed U := by
    apply isSeqClosed_iff_isClosed.mp
    intro b z hb hlim
    have hlimC : Tendsto (fun n => (b n).val) atTop (𝓝 z.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp hlim
    rcases meromorphicNFAt_iff_analyticAt_or.mp (hw (mem_univ z.val)) with hza | ⟨hzm,hzo,hz0⟩
    · have hle : ‖w z.val‖ ≤ 1 := le_of_tendsto (hza.continuousAt.norm.tendsto.comp hlimC)
        (Eventually.of_forall (fun n => (hb n).2.le))
      exact ⟨hza,lt_of_le_of_ne hle (hno z.val z.property)⟩
    · have hnot : ¬ AnalyticAt ℂ w z.val := fun hza => not_lt_of_ge hza.meromorphicOrderAt_nonneg hzo
      have hne : ∀ n, (b n).val ≠ z.val := by
        intro n hn
        apply hnot
        simpa only [hn] using (hb n).1
      have hseq : Tendsto (fun n => (b n).val) atTop (𝓝[≠] z.val) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlimC,Eventually.of_forall hne⟩
      have hpole : Tendsto (fun t => ‖w t‖) (𝓝[≠] z.val) atTop :=
        tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hzo)
      obtain ⟨n,hn⟩ := ((hpole.comp hseq).eventually_gt_atTop 1).exists
      exact False.elim (not_lt_of_ge (hb n).2.le hn)
  have hU : U = univ := (show IsClopen U from ⟨hUclosed,hUopen⟩).eq_univ ⟨⟨a,haS⟩,haa,had⟩
  intro t ht
  have h : (⟨t,ht⟩:S) ∈ U := by rw [hU]; trivial
  exact h

end HarperSquare.ProveWalk
