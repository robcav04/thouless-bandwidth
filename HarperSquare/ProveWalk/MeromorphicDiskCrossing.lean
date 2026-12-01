import HarperSquare.ProveWalk.MeromorphicLiouville
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

/-! Proposition 7.3 Step 2: a nonconstant meromorphic
multiplier starting in the disk meets the physical unit circle.
The usual crossing argument is expressed with analytic disk neighborhoods;
normal-form poles cannot be limits of bounded disk values. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_disk_crossing (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hnon : ¬ ∃ c, ∀ t, f t = c) (ha0 : AnalyticAt ℂ f 0) (hd0 : ‖f 0‖ < 1) :
    ∃ t : ℂ, ‖f t‖ = 1 := by
  by_contra h
  push_neg at h
  let U : Set ℂ := {t | AnalyticAt ℂ f t ∧ ‖f t‖ < 1}
  have hUopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hnorm : ∀ᶠ t in 𝓝 z, ‖f t‖ < 1 :=
      hz.1.continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)
    exact hz.1.eventually_analyticAt.and hnorm
  have hUclosed : IsClosed U := by
    apply isSeqClosed_iff_isClosed.mp
    intro a z ha hlim
    rcases meromorphicNFAt_iff_analyticAt_or.mp (hf (mem_univ z)) with hza | ⟨hzm,hzo,hz0⟩
    · have hle : ‖f z‖ ≤ 1 := le_of_tendsto (hza.continuousAt.norm.tendsto.comp hlim)
        (Eventually.of_forall (fun n => (ha n).2.le))
      exact ⟨hza,lt_of_le_of_ne hle (h z)⟩
    · have hnot : ¬ AnalyticAt ℂ f z := fun hza => not_lt_of_ge hza.meromorphicOrderAt_nonneg hzo
      have hne : ∀ n, a n ≠ z := by
        intro n hn
        apply hnot
        simpa only [hn] using (ha n).1
      have hseq : Tendsto a atTop (𝓝[≠] z) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hne⟩
      have hpole : Tendsto (fun t => ‖f t‖) (𝓝[≠] z) atTop :=
        tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hzo)
      obtain ⟨n,hn⟩ := ((hpole.comp hseq).eventually_gt_atTop 1).exists
      exact False.elim (not_lt_of_ge (ha n).2.le hn)
  have hU : U = univ := (show IsClopen U from ⟨hUclosed,hUopen⟩).eq_univ ⟨0,ha0,hd0⟩
  obtain ⟨t,ht⟩ := nonconstant_meromorphic_nf_has_outside f hf hnon
  have htU : t ∈ U := by rw [hU]; trivial
  exact not_lt_of_ge htU.2.le ht

end HarperSquare.ProveWalk
