import HarperSquare.ProveFlow.ChartGerms
import Mathlib.Analysis.Meromorphic.NormalForm

noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem germ_chart_coord_analytic {X : Type*} [TopologicalSpace X]
    (C : GermChart X) (p : X) (hp : p ∈ C.source) :
    AnalyticAt ℂ (fun t => C.coord (C.localFlow t p)) 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((germ_chart_local_deriv C p hp).mono fun _ h => h.differentiableAt)

theorem germ_chart_coord_analytic_equiv {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (C : GermChart X)
    (e : (Fin C.dim → ℂ) ≃L[ℂ] E) (p : X) (hp : p ∈ C.source) :
    AnalyticAt ℂ (fun t => e (C.coord (C.localFlow t p))) 0 :=
  (e.toContinuousLinearMap.analyticAt _).comp (germ_chart_coord_analytic C p hp)

theorem analytic_pair_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a : ℂ → E × F} {t : ℂ}
    (ha : AnalyticAt ℂ a t) : AnalyticAt ℂ (fun s => (a s).1) t :=
  analyticAt_fst.comp ha

theorem analytic_pair_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a : ℂ → E × F} {t : ℂ}
    (ha : AnalyticAt ℂ a t) : AnalyticAt ℂ (fun s => (a s).2) t :=
  analyticAt_snd.comp ha
theorem meromorphic_r {a : ℂ → ℂ} {t : ℂ} (ha : MeromorphicAt a t) :
    MeromorphicAt (fun s => r (a s)) t := by
  unfold r
  exact ha.fun_add ha.fun_inv

theorem level_chart_local_meromorphic (f : Flux) (x : ℝ) (hx : |x| < 1) (j : Fin 5)
    (p : ResolvedLevel f x) (hp : p ∈ (levelCharts f x hx j).source) :
    MeromorphicAt (fun t => (torusCoord ((levelCharts f x hx j).localFlow t p).val).1) 0 ∧
    MeromorphicAt (fun t => (torusCoord ((levelCharts f x hx j).localFlow t p).val).2) 0 := by
  fin_cases j
  · have ha := germ_chart_coord_analytic_equiv (torusGermChart f x) pairCoordinates p hp
    change AnalyticAt ℂ (fun t => torusCoord ((torusGermChart f x).localFlow t p).val) 0 at ha
    exact ⟨(analytic_pair_fst ha).meromorphicAt,(analytic_pair_snd ha).meromorphicAt⟩
  · let C := stopInfinityGermChart f x hx
    have ha := germ_chart_coord_analytic_equiv C tripleCoordinates p hp
    change AnalyticAt ℂ (fun t => stopInfinityCoord (C.localFlow t p).val) 0 at ha
    have he : (fun t => torusCoord (C.localFlow t p).val) =ᶠ[𝓝 (0:ℂ)]
        (fun t => stopInfinityTorus (stopInfinityCoord (C.localFlow t p).val)) := by
      filter_upwards [germ_chart_local_stay C p hp] with t ht
      have h := congrArg torusCoord (stopInfinity_reconstruction_on_level f x (C.localFlow t p) ht)
      rw [stopInfinityReconstruct_torusCoord] at h
      exact h.symm
    constructor
    · exact ((analytic_pair_fst ha).meromorphicAt.fun_inv).congr ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.fst h.symm)
    · exact (analytic_pair_fst (analytic_pair_snd ha)).meromorphicAt.congr ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.snd h.symm)
  · let C := stopZeroGermChart f x hx
    have ha := germ_chart_coord_analytic_equiv C tripleCoordinates p hp
    change AnalyticAt ℂ (fun t => stopZeroCoord f (C.localFlow t p).val) 0 at ha
    have he : (fun t => torusCoord (C.localFlow t p).val) =ᶠ[𝓝 (0:ℂ)]
        (fun t => stopZeroTorus f (stopZeroCoord f (C.localFlow t p).val)) := by
      filter_upwards [germ_chart_local_stay C p hp] with t ht
      have h := congrArg torusCoord (stopZero_reconstruction_on_level f x (C.localFlow t p) ht)
      rw [stopZeroReconstruct_torusCoord] at h
      exact h.symm
    constructor
    · exact (analytic_pair_fst ha).meromorphicAt.congr ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.fst h.symm)
    · exact ((MeromorphicAt.const (reciprocityPhase f) 0).fun_div (analytic_pair_fst (analytic_pair_snd ha)).meromorphicAt).congr
        ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.snd h.symm)
  · let C := channelGermChart f x true
    change MeromorphicAt (fun t => (torusCoord (C.localFlow t p).val).1) 0 ∧
      MeromorphicAt (fun t => (torusCoord (C.localFlow t p).val).2) 0
    have ha := germ_chart_coord_analytic_equiv C pairCoordinates p hp
    change AnalyticAt ℂ (fun t => channelCoord true (C.localFlow t p).val) 0 at ha
    have he : (fun t => torusCoord (C.localFlow t p).val) =ᶠ[𝓝 (0:ℂ)]
        (fun t => channelTorus true (channelCoord true (C.localFlow t p).val)) := by
      filter_upwards [germ_chart_local_stay C p hp] with t ht
      have h := congrArg torusCoord (channel_reconstruction_on_level f x true (C.localFlow t p) ht)
      rw [channelReconstruct_torusCoord] at h
      exact h.symm
    exact ⟨(analytic_pair_fst ha).meromorphicAt,
      ((meromorphic_r (analytic_pair_fst ha).meromorphicAt).fun_div (analytic_pair_snd ha).meromorphicAt).congr
        ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.snd h.symm)⟩
  · let C := channelGermChart f x false
    change MeromorphicAt (fun t => (torusCoord (C.localFlow t p).val).1) 0 ∧
      MeromorphicAt (fun t => (torusCoord (C.localFlow t p).val).2) 0
    have ha := germ_chart_coord_analytic_equiv C pairCoordinates p hp
    change AnalyticAt ℂ (fun t => channelCoord false (C.localFlow t p).val) 0 at ha
    have he : (fun t => torusCoord (C.localFlow t p).val) =ᶠ[𝓝 (0:ℂ)]
        (fun t => channelTorus false (channelCoord false (C.localFlow t p).val)) := by
      filter_upwards [germ_chart_local_stay C p hp] with t ht
      have h := congrArg torusCoord (channel_reconstruction_on_level f x false (C.localFlow t p) ht)
      rw [channelReconstruct_torusCoord] at h
      exact h.symm
    exact ⟨(analytic_pair_fst ha).meromorphicAt,
      ((analytic_pair_snd ha).meromorphicAt.fun_div (meromorphic_r (analytic_pair_fst ha).meromorphicAt)).congr
        ((he.filter_mono nhdsWithin_le_nhds).mono fun t h => congrArg Prod.snd h.symm)⟩

theorem level_action_meromorphic (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (G : UniformLocalComplexFlow (ResolvedLevel f x))
    (hG : ∀ j p, p ∈ (levelCharts f x hx.2 j).source →
      (fun t => G.globalAct t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (levelCharts f x hx.2 j).localFlow t p))
    (p : ResolvedLevel f x) :
    MeromorphicOn (fun t => (torusCoord (G.globalAct t p).val).1) univ ∧
    MeromorphicOn (fun t => (torusCoord (G.globalAct t p).val).2) univ := by
  have hlocal (s : ℂ) :
      MeromorphicAt (fun t => (torusCoord (G.globalAct (t+s) p).val).1) 0 ∧
      MeromorphicAt (fun t => (torusCoord (G.globalAct (t+s) p).val).2) 0 := by
    obtain ⟨j,hj⟩ := levelCharts_cover f x hx (G.globalAct s p)
    have hm := level_chart_local_meromorphic f x hx.2 j (G.globalAct s p) hj
    have he := hG j (G.globalAct s p) hj
    have hpair : (fun t => torusCoord (G.globalAct (t+s) p).val) =ᶠ[𝓝 (0:ℂ)]
        (fun t => torusCoord ((levelCharts f x hx.2 j).localFlow t (G.globalAct s p)).val) := by
      filter_upwards [he] with t ht
      rw [G.global_add,ht]
    exact ⟨hm.1.congr ((hpair.filter_mono nhdsWithin_le_nhds).mono fun t ht => congrArg Prod.fst ht.symm),
      hm.2.congr ((hpair.filter_mono nhdsWithin_le_nhds).mono fun t ht => congrArg Prod.snd ht.symm)⟩
  constructor <;> intro s _
  · simpa only [zero_add] using (meromorphicAt_comp_add_const_iff_meromorphicAt (f := fun t => (torusCoord (G.globalAct t p).val).1) (x := 0) (c := s)).mp (hlocal s).1
  · simpa only [zero_add] using (meromorphicAt_comp_add_const_iff_meromorphicAt (f := fun t => (torusCoord (G.globalAct t p).val).2) (x := 0) (c := s)).mp (hlocal s).2

end HarperSquare.ProveFlow
