import HarperSquare.ProveFlow.ODEBasics
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv

/-! Uniqueness and continuation along the physical real oval in Lemma 6.4(ii).
The complex orbit is already given; no alternative construction of it is used. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

theorem nf_regular_or_pole (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ) (s : ℂ) :
    AnalyticAt ℂ f s ∨ Tendsto (fun t => ‖f t‖) (𝓝[≠] s) atTop := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp (hf (mem_univ s)) with h | h
  · exact Or.inl h
  · exact Or.inr (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg h.2.1))

theorem real_punctured_tendsto (s : ℝ) :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] s) (𝓝[≠] (s:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using ht

theorem analytic_real_germ_eq (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0)
    (he : (fun t : ℝ => f t) =ᶠ[𝓝 0] (fun t => g t)) : f =ᶠ[𝓝 (0:ℂ)] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  exact (real_punctured_tendsto 0).frequently
    (he.filter_mono nhdsWithin_le_nhds).frequently

/-- Following the real oval identifies a given meromorphic solution with
the real elapsed-time parametrisation, including across coordinate poles. -/
theorem meromorphic_pair_real_propagation (w z : ℂ → ℂ)
    (hw : MeromorphicNFOn w univ) (hz : MeromorphicNFOn z univ)
    (V : (ℂ × ℂ) → (ℂ × ℂ)) (y : ℝ → ℂ × ℂ)
    (hy : ∀ s, HasDerivAt y (V (y s)) s)
    (hV : ∀ s, AnalyticAt ℂ V (y s))
    (hne : ∀ s, (y s).1 ≠ 0 ∧ (y s).2 ≠ 0)
    (hODE : ∀ s, AnalyticAt ℂ w s → AnalyticAt ℂ z s → w s ≠ 0 → z s ≠ 0 →
      HasDerivAt w (V (w s,z s)).1 s ∧ HasDerivAt z (V (w s,z s)).2 s)
    (hw0 : AnalyticAt ℂ w 0) (hz0 : AnalyticAt ℂ z 0)
    (h0 : (w 0,z 0) = y 0) :
    ∀ s : ℝ, AnalyticAt ℂ w s ∧ AnalyticAt ℂ z s ∧ (w s,z s) = y s := by
  let F : ℝ → ℂ × ℂ := fun s => (w s,z s)
  let S : Set ℝ := {s | AnalyticAt ℂ w s ∧ AnalyticAt ℂ z s ∧ F s = y s}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hwn : w s ≠ 0 := by
      rw [show w s = (y s).1 from congrArg Prod.fst hs.2.2]
      exact (hne s).1
    have hzn : z s ≠ 0 := by
      rw [show z s = (y s).2 from congrArg Prod.snd hs.2.2]
      exact (hne s).2
    have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 s) (𝓝 (s:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto
    have hanw := ht.eventually hs.1.eventually_analyticAt
    have hanz := ht.eventually hs.2.1.eventually_analyticAt
    have hnw := ht.eventually (hs.1.continuousAt.eventually_ne hwn)
    have hnz := ht.eventually (hs.2.1.continuousAt.eventually_ne hzn)
    have hF : ∀ᶠ r in 𝓝 s, HasDerivAt F (V (F r)) r := by
      filter_upwards [hanw,hanz,hnw,hnz] with r hrw hrz hrwn hrzn
      obtain ⟨hdw,hdz⟩ := hODE r hrw hrz hrwn hrzn
      exact hdw.comp_ofReal.prodMk hdz.comp_ofReal
    have he := local_real_ode_unique V F y s (by simpa only [hs.2.2] using hV s)
      hF (Eventually.of_forall hy) hs.2.2
    filter_upwards [hanw,hanz,he] with r hrw hrz her
    exact ⟨hrw,hrz,her⟩
  have hclosed : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro u s hu hlim
    by_cases h : ∃ n, u n = s
    · obtain ⟨n,hn⟩ := h
      exact hn ▸ hu n
    have hpath : Tendsto (fun n => (u n:ℂ)) atTop (𝓝[≠] (s:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp hlim,
        Eventually.of_forall fun n => ?_⟩
      simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using
        (show u n ≠ s from fun hn => h ⟨n,hn⟩)
    have hfinitew : Tendsto (fun n => ‖w (u n)‖) atTop (𝓝 ‖(y s).1‖) := by
      apply (((hy s).continuousAt.fst.tendsto.comp hlim).norm).congr'
      exact Eventually.of_forall fun n => (congrArg (fun p : ℂ × ℂ => ‖p.1‖) (hu n).2.2).symm
    have hfinitez : Tendsto (fun n => ‖z (u n)‖) atTop (𝓝 ‖(y s).2‖) := by
      apply (((hy s).continuousAt.snd.tendsto.comp hlim).norm).congr'
      exact Eventually.of_forall fun n => (congrArg (fun p : ℂ × ℂ => ‖p.2‖) (hu n).2.2).symm
    have haw : AnalyticAt ℂ w s := by
      rcases nf_regular_or_pole w hw s with h | h
      · exact h
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinitew (h.comp hpath))
    have haz : AnalyticAt ℂ z s := by
      rcases nf_regular_or_pole z hz s with h | h
      · exact h
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinitez (h.comp hpath))
    refine ⟨haw,haz,?_⟩
    have hFc : ContinuousAt F s :=
      (haw.differentiableAt.hasDerivAt.comp_ofReal.prodMk
        haz.differentiableAt.hasDerivAt.comp_ofReal).continuousAt
    exact tendsto_nhds_unique
      ((hFc.tendsto.comp hlim).congr' (Eventually.of_forall fun n => (hu n).2.2))
      ((hy s).continuousAt.tendsto.comp hlim)
  have hnonempty : S.Nonempty := by
    refine ⟨0,?_,?_,?_⟩
    · simpa using hw0
    · simpa using hz0
    · simpa [F] using h0
  have hall : S = univ := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ hnonempty
  intro s
  exact show s ∈ S from hall ▸ mem_univ s

end HarperSquare.ProveFlow
