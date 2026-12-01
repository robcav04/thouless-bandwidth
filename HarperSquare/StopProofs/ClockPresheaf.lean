import HarperSquare.StopProofs.AnalyticPresheaf
import HarperSquare.StopProofs.AnalyticBranches

noncomputable section
open scoped Topology
open Filter Set TopologicalSpace CategoryTheory
namespace HarperSquare.StopProofs

def clockAdmissible (f : Flux) (t k : ℝ) (v : BranchValue) : Prop :=
  (tiedTick f k t).charpoly.eval v.1=0 ∧ 0<v.2 ∧
    (Real.sin k≠0 → v.2=elapsedSlope f k v.1)

lemma punctured_avoid (a y : ℝ) : ∀ᶠ u in 𝓝[≠] y, u≠a := by
  by_cases h : y=a
  · subst y
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hu
  · exact (continuousAt_id.eventually_ne h).filter_mono nhdsWithin_le_nhds

lemma clock_section_exists (f : Flux) (t a : ℝ) (z : ℝ → ℂ) (v : ℝ → ℝ)
    (hz : AnalyticAt ℝ z a) (hv : AnalyticAt ℝ v a) (hp : 0<v a)
    (hr : ∀ᶠ u in 𝓝 a, (tiedTick f u t).charpoly.eval (z u)=0)
    (hs : ∀ᶠ u in 𝓝 a, Real.sin u≠0 → v u=elapsedSlope f u (z u)) :
    ∃ (U : Opens ℝ) (ha : a∈U) (S : BranchSection (clockAdmissible f t) U),
      S.val=ᶠ[𝓝 a] (fun u => (z u,v u)) := by
  have he := hz.eventually_analyticAt.and (hv.eventually_analyticAt.and
    (hr.and (hs.and (hv.continuousAt.eventually_const_lt hp))))
  obtain ⟨O,hO,hOo,ha⟩ := mem_nhds_iff.mp he
  let U : Opens ℝ := ⟨O,hOo⟩
  let S : BranchSection (clockAdmissible f t) U :=
    ⟨(U : Set ℝ).indicator (fun u => (z u,v u)),by
      intro u hu
      apply ((hO hu).1.prod (hO hu).2.1).congr
      filter_upwards [hOo.mem_nhds hu] with w hw
      exact (Set.indicator_of_mem hw (fun u => (z u,v u))).symm,by
      intro u hu
      rw [Set.indicator_of_mem hu]
      exact ⟨(hO hu).2.2.1,(hO hu).2.2.2.2,(hO hu).2.2.2.1⟩,by
      intro u hu
      exact Set.indicator_of_notMem hu _⟩
  refine ⟨U,ha,S,?_⟩
  filter_upwards [hOo.mem_nhds ha] with u hu
  exact Set.indicator_of_mem hu (fun u => (z u,v u))

lemma clock_germ_matches_at {ι : Type*} [Fintype ι] (f : Flux) (t a : ℝ)
    (Z : ι → ℝ → ℂ) (V : ι → ℝ → ℝ)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) a) (hV : ∀ i, AnalyticAt ℝ (V i) a)
    (hrun : ∀ i, ∀ᶠ u in 𝓝 a, Real.sin u≠0 → V i u=elapsedSlope f u (Z i u))
    (henum : ∀ᶠ u in 𝓝[≠] a, ∀ z∈tickRoots f u t, ∃ i, z=Z i u)
    (b : ToType ((branchPresheaf (clockAdmissible f t)).stalk a)) :
    ∃ (W : Opens ℝ) (haW : a∈W) (s : BranchSection (clockAdmissible f t) W) (i : ι),
      (branchPresheaf (clockAdmissible f t)).germ W a haW s=b ∧
      s.val=ᶠ[𝓝 a] (fun u => (Z i u,V i u)) ∧ 0<V i a := by
  obtain ⟨W,haW,s,hs⟩ := (branchPresheaf (clockAdmissible f t)).exists_germ_eq b
  have hmem : ∀ᶠ u in 𝓝[≠] a, ∃ i, (s.val u).1=Z i u := by
    have hW : ∀ᶠ u in 𝓝 a, u∈W := W.isOpen.mem_nhds haW
    filter_upwards [henum,hW.filter_mono nhdsWithin_le_nhds] with u hu hw
    apply hu
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using (s.admissible u hw).1
  obtain ⟨i,hi⟩ := finite_analytic_choice (fun u => (s.val u).1) Z a
    (analyticAt_fst.comp (s.analytic a haW)) hZ hmem
  have hv : (fun u => (s.val u).2)=ᶠ[𝓝 a] V i := by
    apply clock_speed_germ f (fun u => (s.val u).1) (Z i) (fun u => (s.val u).2)
      (V i) a (analyticAt_snd.comp (s.analytic a haW)).continuousAt (hV i).continuousAt hi
    · filter_upwards [W.isOpen.mem_nhds haW] with u hu
      exact (s.admissible u hu).2.2
    · exact hrun i
  refine ⟨W,haW,s,i,hs,?_,?_⟩
  · filter_upwards [hi,hv] with u hi hv
    exact Prod.ext hi hv
  · have he : (s.val a).2=V i a := hv.self_of_nhds
    rw [← he]
    exact (s.admissible a haW).2.1

lemma clock_section_matches_at {ι : Type*} [Fintype ι] (f : Flux) (t a : ℝ)
    (Z : ι → ℝ → ℂ) (V : ι → ℝ → ℝ)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) a) (hV : ∀ i, AnalyticAt ℝ (V i) a)
    (hrun : ∀ i, ∀ᶠ u in 𝓝 a, Real.sin u≠0 → V i u=elapsedSlope f u (Z i u))
    (henum : ∀ᶠ u in 𝓝[≠] a, ∀ z∈tickRoots f u t, ∃ i, z=Z i u)
    (S : BranchSection (clockAdmissible f t) ⊤) :
    ∃ i, S.val=ᶠ[𝓝 a] (fun u => (Z i u,V i u)) ∧ 0<V i a := by
  obtain ⟨W,haW,s,i,hs,hsi,hpos⟩ := clock_germ_matches_at f t a Z V hZ hV hrun henum
    ((branchPresheaf (clockAdmissible f t)).germ ⊤ a (by trivial) S)
  have he := branch_germ_eventuallyEq (clockAdmissible f t) a haW (by trivial) s S hs
  exact ⟨i,he.symm.trans hsi,hpos⟩

lemma clock_germ_matches {ι : Type*} [Fintype ι] (f : Flux) (t a : ℝ)
    (U : Opens ℝ) (Z : ι → ℝ → ℂ) (V : ι → ℝ → ℝ)
    (hZ : ∀ i, AnalyticOnNhd ℝ (Z i) (U : Set ℝ))
    (hV : ∀ i, AnalyticOnNhd ℝ (V i) (U : Set ℝ))
    (hrun : ∀ i u, u∈U → Real.sin u≠0 → V i u=elapsedSlope f u (Z i u))
    (henum : ∀ u, u∈U → u≠a → ∀ z∈tickRoots f u t, ∃ i, z=Z i u)
    (y : ℝ) (hy : y∈U) (b : ToType ((branchPresheaf (clockAdmissible f t)).stalk y)) :
    ∃ (W : Opens ℝ) (hyW : y∈W) (s : BranchSection (clockAdmissible f t) W) (i : ι),
      (branchPresheaf (clockAdmissible f t)).germ W y hyW s=b ∧
      s.val=ᶠ[𝓝 y] (fun u => (Z i u,V i u)) ∧ 0<V i y := by
  obtain ⟨W,hyW,s,hs⟩ := (branchPresheaf (clockAdmissible f t)).exists_germ_eq b
  have hroot : ∀ᶠ u in 𝓝 y, (tiedTick f u t).charpoly.eval (s.val u).1=0 := by
    filter_upwards [W.isOpen.mem_nhds hyW] with u hu
    exact (s.admissible u hu).1
  have hmem : ∀ᶠ u in 𝓝[≠] y, ∃ i, (s.val u).1=Z i u := by
    have hUy : ∀ᶠ u in 𝓝 y, u∈U := U.isOpen.mem_nhds hy
    filter_upwards [hUy.filter_mono nhdsWithin_le_nhds,
      hroot.filter_mono nhdsWithin_le_nhds,punctured_avoid a y] with u hu hr hua
    apply henum u hu hua
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
  obtain ⟨i,hi⟩ := finite_analytic_choice (fun u => (s.val u).1) Z y
    (analyticAt_fst.comp (s.analytic y hyW)) (fun i => hZ i y hy) hmem
  have hv : (fun u => (s.val u).2)=ᶠ[𝓝 y] V i := by
    apply clock_speed_germ f (fun u => (s.val u).1) (Z i) (fun u => (s.val u).2)
      (V i) y (analyticAt_snd.comp (s.analytic y hyW)).continuousAt (hV i y hy).continuousAt hi
    · filter_upwards [W.isOpen.mem_nhds hyW] with u hu
      exact (s.admissible u hu).2.2
    · filter_upwards [U.isOpen.mem_nhds hy] with u hu
      exact hrun i u hu
  refine ⟨W,hyW,s,i,hs,?_,?_⟩
  · filter_upwards [hi,hv] with u hi hv
    exact Prod.ext hi hv
  · have he : (s.val y).2=V i y := hv.self_of_nhds
    rw [← he]
    exact (s.admissible y hyW).2.1

lemma clock_local_germ_surjective {ι : Type*} [Fintype ι] (f : Flux) (t a : ℝ)
    (Z : ι → ℝ → ℂ) (V : ι → ℝ → ℝ)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) a) (hV : ∀ i, AnalyticAt ℝ (V i) a)
    (hne : ∀ i, V i a≠0)
    (hroot : ∀ i, ∀ᶠ u in 𝓝 a, (tiedTick f u t).charpoly.eval (Z i u)=0)
    (hrun : ∀ i, ∀ᶠ u in 𝓝 a, Real.sin u≠0 → V i u=elapsedSlope f u (Z i u))
    (henum : ∀ᶠ u in 𝓝[≠] a, ∀ z∈tickRoots f u t, ∃ i, z=Z i u) :
    ∃ U : Opens ℝ, a∈U ∧ _root_.IsPreconnected (U : Set ℝ) ∧
      ∀ y (hy : y∈U), Function.Surjective
        ((branchPresheaf (clockAdmissible f t)).germ U y hy) := by
  classical
  have hsign : ∀ i, ∀ᶠ u in 𝓝 a, (0<V i u ↔ 0<V i a) := by
    intro i
    rcases (hne i).lt_or_gt with hn | hp
    · filter_upwards [(hV i).continuousAt.eventually_lt_const hn] with u hu
      exact iff_of_false (not_lt_of_ge hu.le) (not_lt_of_ge hn.le)
    · filter_upwards [(hV i).continuousAt.eventually_const_lt hp] with u hu
      exact iff_of_true hu hp
  have he : ∀ᶠ u in 𝓝 a, u≠a → ∀ z∈tickRoots f u t, ∃ i, z=Z i u := by
    rw [eventually_nhdsWithin_iff] at henum
    simpa only [mem_compl_iff,mem_singleton_iff] using henum
  have hall : ∀ᶠ u in 𝓝 a,
      (∀ i, AnalyticAt ℝ (Z i) u ∧ AnalyticAt ℝ (V i) u ∧
        (tiedTick f u t).charpoly.eval (Z i u)=0 ∧
        (Real.sin u≠0 → V i u=elapsedSlope f u (Z i u)) ∧
        (0<V i u ↔ 0<V i a)) ∧
      (u≠a → ∀ z∈tickRoots f u t, ∃ i, z=Z i u) := by
    apply (eventually_all.mpr (fun i =>
      ((hZ i).eventually_analyticAt.and ((hV i).eventually_analyticAt.and
        ((hroot i).and ((hrun i).and (hsign i))))))).and he
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hall
  let U : Opens ℝ := ⟨Metric.ball a ε,Metric.isOpen_ball⟩
  have ha : a∈U := Metric.mem_ball_self hε
  have hU : _root_.IsPreconnected (U : Set ℝ) := (convex_ball a ε).isPreconnected
  have hZU : ∀ i, AnalyticOnNhd ℝ (Z i) (U : Set ℝ) := fun i u hu => (hball hu).1 i |>.1
  have hVU : ∀ i, AnalyticOnNhd ℝ (V i) (U : Set ℝ) := fun i u hu => (hball hu).1 i |>.2.1
  have hrU : ∀ i u, u∈U → Real.sin u≠0 → V i u=elapsedSlope f u (Z i u) :=
    fun i u hu => ((hball hu).1 i).2.2.2.1
  have heU : ∀ u, u∈U → u≠a → ∀ z∈tickRoots f u t, ∃ i, z=Z i u :=
    fun u hu => (hball hu).2
  refine ⟨U,ha,hU,?_⟩
  intro y hy b
  obtain ⟨W,hyW,s,i,hs,hsi,hpos⟩ := clock_germ_matches f t a U Z V hZU hVU hrU heU y hy b
  have hpositive : ∀ u∈U, 0<V i u := by
    intro u hu
    exact (((hball hu).1 i).2.2.2.2).mpr
      ((((hball hy).1 i).2.2.2.2).mp hpos)
  let S : BranchSection (clockAdmissible f t) U :=
    ⟨(U : Set ℝ).indicator (fun u => (Z i u,V i u)),by
      intro u hu
      apply ((hZU i u hu).prod (hVU i u hu)).congr
      filter_upwards [U.isOpen.mem_nhds hu] with v hv
      exact (Set.indicator_of_mem hv (fun u => (Z i u,V i u))).symm,by
      intro u hu
      rw [Set.indicator_of_mem hu]
      exact ⟨((hball hu).1 i).2.2.1,hpositive u hu,hrU i u hu⟩,by
      intro u hu
      exact Set.indicator_of_notMem hu _⟩
  refine ⟨S,?_⟩
  apply (branch_germ_eq_of_eventuallyEq (clockAdmissible f t) y hy hyW S s ?_).trans hs
  filter_upwards [hsi,U.isOpen.mem_nhds hy] with u hsi hu
  exact (Set.indicator_of_mem hu (fun u => (Z i u,V i u))).trans hsi.symm

end HarperSquare.StopProofs
