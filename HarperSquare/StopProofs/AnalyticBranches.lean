import HarperSquare.StopProofs.BranchCharts
import HarperSquare.StopProofs.FiniteRoots

noncomputable section
open scoped Topology
open Filter Set Matrix Polynomial
namespace HarperSquare.StopProofs

lemma finite_analytic_choice {ι : Type*} [Fintype ι] (f : ℝ → ℂ) (z : ι → ℝ → ℂ) (a : ℝ)
    (hf : AnalyticAt ℝ f a) (hz : ∀ i, AnalyticAt ℝ (z i) a)
    (hmem : ∀ᶠ x in 𝓝[≠] a, ∃ i, f x=z i x) : ∃ i, f=ᶠ[𝓝 a] z i := by
  by_contra h
  have hne : ∀ i, ∀ᶠ x in 𝓝[≠] a, f x≠z i x := by
    intro i
    apply (hf.eventually_eq_or_eventually_ne (hz i)).resolve_left
    intro he
    exact h ⟨i,he⟩
  have hAll := eventually_all.mpr hne
  obtain ⟨x,⟨i,hi⟩,hn⟩ := (hmem.and hAll).exists
  exact hn i hi

lemma continuous_germ_of_punctured {F : Type*} [TopologicalSpace F] [T2Space F]
    (f g : ℝ → F) (a : ℝ) (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f=ᶠ[𝓝[≠] a] g) : f=ᶠ[𝓝 a] g := by
  have h₀ : f a=g a := tendsto_nhds_unique
    ((hf.mono_left nhdsWithin_le_nhds).congr' h) (hg.mono_left nhdsWithin_le_nhds)
  have he : ∀ᶠ x in 𝓝 a, x≠a → f x=g x := by
    change (∀ᶠ x in 𝓝[≠] a, f x=g x) at h
    rw [eventually_nhdsWithin_iff] at h
    simpa only [mem_compl_iff,mem_singleton_iff] using h
  filter_upwards [he] with x hx
  by_cases hxa : x=a
  · simpa only [hxa] using h₀
  · exact hx hxa

lemma running_punctured (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, Real.sin x≠0 := by
  by_cases ha : Real.sin a≠0
  · exact (Real.continuous_sin.continuousAt.eventually_ne ha).filter_mono nhdsWithin_le_nhds
  · have hs : Real.sin a=0 := not_ne_iff.mp ha
    have hc : Real.cos a≠0 := by
      intro h
      have hi := Real.sin_sq_add_cos_sq a
      simp [hs,h] at hi
    simpa only [hs,ne_eq] using (Real.hasDerivAt_sin a).eventually_ne hc

lemma clock_speed_germ (f : Flux) (z w : ℝ → ℂ) (v u : ℝ → ℝ) (a : ℝ)
    (hv : ContinuousAt v a) (hu : ContinuousAt u a) (hzw : z=ᶠ[𝓝 a] w)
    (hz : ∀ᶠ k in 𝓝 a, Real.sin k≠0 → v k=elapsedSlope f k (z k))
    (hw : ∀ᶠ k in 𝓝 a, Real.sin k≠0 → u k=elapsedSlope f k (w k)) :
    v=ᶠ[𝓝 a] u := by
  apply continuous_germ_of_punctured v u a hv hu
  filter_upwards [hzw.filter_mono nhdsWithin_le_nhds,hz.filter_mono nhdsWithin_le_nhds,
    hw.filter_mono nhdsWithin_le_nhds,running_punctured a] with k hzw hz hw hk
  rw [hz hk,hw hk,hzw]

lemma clock_charts_enumerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Flux) (a t : ℝ) (z₀ : ι → ℂ) (v₀ : ι → ℝ)
    (L : ∀ i, LocalClockChart f a t (z₀ i) (v₀ i)) (d : ι → ℂ)
    (hd : ∀ i, HasDerivAt (fun k => (L i).z (k,t)) (d i) a)
    (hinj : Function.Injective (fun i => (z₀ i,d i))) (hcard : Fintype.card ι=2*f.q) :
    ∀ᶠ k in 𝓝[≠] a, tickRoots f k t=Finset.univ.image (fun i => (L i).z (k,t)) := by
  have hpair : Function.Injective (fun i => ((L i).z (a,t),d i)) := by
    simpa only [LocalClockChart.initial_z] using hinj
  have hi := eventually_injective_branches (fun i k => (L i).z (k,t)) d a hd hpair
  have hr : ∀ᶠ k in 𝓝 a, ∀ i, (tiedTick f k t).charpoly.eval ((L i).z (k,t))=0 := by
    apply eventually_all.mpr
    intro i
    have hm : ContinuousAt (fun k : ℝ => (k,t)) a := continuousAt_id.prodMk continuousAt_const
    exact hm.tendsto.eventually (L i).root
  filter_upwards [hi,hr.filter_mono nhdsWithin_le_nhds] with k hi hr
  exact polynomial_roots_eq_image _ (Matrix.charpoly_monic _).ne_zero _ hi hr
    (by simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin] using hcard.symm)

lemma joint_chart_of_enumeration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Flux) (a t : ℝ) (z₀ : ι → ℂ) (v₀ : ι → ℝ)
    (L : ∀ i, LocalClockChart f a t (z₀ i) (v₀ i))
    (henum : ∀ᶠ k in 𝓝[≠] a, tickRoots f k t=Finset.univ.image (fun i => (L i).z (k,t)))
    (z : ℝ → ℂ) (v : ℝ → ℝ) (hz : AnalyticAt ℝ z a) (hv : AnalyticAt ℝ v a)
    (hroot : ∀ᶠ k in 𝓝 a, (tiedTick f k t).charpoly.eval (z k)=0)
    (hrun : ∀ᶠ k in 𝓝 a, Real.sin k≠0 → v k=elapsedSlope f k (z k)) (hpos : 0<v a) :
    ∃ (Z : ℝ × ℝ → ℂ) (V : ℝ × ℝ → ℝ),
      AnalyticAt ℝ Z (a,t) ∧ AnalyticAt ℝ V (a,t) ∧
      (∀ᶠ kt in 𝓝 (a,t), (tiedTick f kt.1 kt.2).charpoly.eval (Z kt)=0 ∧
        0<V kt ∧ (Real.sin kt.1≠0 → V kt=elapsedSlope f kt.1 (Z kt))) ∧
      ∀ᶠ k in 𝓝 a, Z (k,t)=z k ∧ V (k,t)=v k := by
  classical
  have hmem : ∀ᶠ k in 𝓝[≠] a, ∃ i, z k=(L i).z (k,t) := by
    filter_upwards [henum,hroot.filter_mono nhdsWithin_le_nhds] with k he hr
    have hm : z k∈tickRoots f k t := by
      simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
    rw [he] at hm
    obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hm
    exact ⟨i,heq.symm⟩
  have hline : AnalyticAt ℝ (fun k : ℝ => (k,t)) a := analyticAt_id.prod analyticAt_const
  obtain ⟨i,heq⟩ := finite_analytic_choice z (fun i k => (L i).z (k,t)) a hz
    (fun i => (L i).analytic_z.comp_of_eq hline rfl) hmem
  have hvL := (L i).analytic_speed.comp_of_eq hline rfl
  have hvs : v=ᶠ[𝓝 a] (fun k => (L i).speed (k,t)) := clock_speed_germ f z _ v _ a
    hv.continuousAt hvL.continuousAt heq hrun
    (hline.continuousAt.tendsto.eventually (L i).running)
  have hp : 0<(L i).speed (a,t) := by
    have he : v a=(L i).speed (a,t) := hvs.self_of_nhds
    rw [← he]
    exact hpos
  refine ⟨(L i).z,(L i).speed,(L i).analytic_z,(L i).analytic_speed,?_,?_⟩
  · filter_upwards [(L i).root,(L i).running,
      (L i).analytic_speed.continuousAt.eventually_const_lt hp] with kt hr hs hp
    exact ⟨hr,hp,hs⟩
  · filter_upwards [heq,hvs] with k he hv
    exact ⟨he.symm,hv.symm⟩

lemma erase_running_constraint (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hc : ∀ᶠ q in 𝓝 p, ContinuousAt F q)
    (hz : ∀ᶠ q in 𝓝 p, Real.sin q.1≠0 → F q=0) : ∀ᶠ q in 𝓝 p, F q=0 := by
  filter_upwards [hc,hz.eventually_nhds] with q hc hz
  have hm : ContinuousAt (fun k : ℝ => (k,q.2)) q.1 := continuousAt_id.prodMk continuousAt_const
  have he : ∀ᶠ k in 𝓝[≠] q.1, F (k,q.2)=0 := by
    filter_upwards [(hm.tendsto.eventually hz).filter_mono nhdsWithin_le_nhds,
      running_punctured q.1] with k hz hk
    exact hz hk
  have hline : ContinuousAt (fun k : ℝ => F (k,q.2)) q.1 := hc.comp_of_eq hm rfl
  exact tendsto_nhds_unique (hline.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) (𝓝[≠] q.1) (𝓝 0)).congr'
      (he.mono (fun k hk => hk.symm)))

end HarperSquare.StopProofs
