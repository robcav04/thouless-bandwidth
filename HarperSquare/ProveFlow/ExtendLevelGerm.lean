import HarperSquare.ProveFlow.OrbitEquations

/-! Proposition 7.2, Step 3: continue an ordinary point of the given
meromorphic solution germ, then identify its coordinate germs by uniqueness.
The meromorphic identity principle includes a pole at the base time. -/
noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem extend_level_germ (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (u z : ℂ → ℂ) (hu : MeromorphicAt u 0) (hz : MeromorphicAt z 0)
    (hreg : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      u t ≠ 0 ∧ z t ≠ 0 ∧ AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t ∧
      D f (u t) (z t) = (4*x:ℂ) ∧ HasDerivAt (fun s => (u s,z s))
        (torusVelocity f (u t,z t)) t) :
    ∃ a : ℂ → ResolvedLevel f x, Continuous a ∧
      MeromorphicOn (fun t => (torusCoord (a t).val).1) univ ∧
      MeromorphicOn (fun t => (torusCoord (a t).val).2) univ ∧
      (∀ s, (a s).val ∈ torusSource → HasDerivAt (fun t => torusCoord (a t).val)
        (torusVelocity f (torusCoord (a s).val)) s) ∧
      (fun t => (torusCoord (a t).val).1) =ᶠ[𝓝[≠] (0:ℂ)] u ∧
      (fun t => (torusCoord (a t).val).2) =ᶠ[𝓝[≠] (0:ℂ)] z := by
  obtain ⟨G,hG⟩ := complete_level_action f x hx
  have hn : {t : ℂ | t ≠ 0 → u t ≠ 0 ∧ z t ≠ 0 ∧ AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t ∧
      D f (u t) (z t) = (4*x:ℂ) ∧ HasDerivAt (fun s => (u s,z s))
        (torusVelocity f (u t,z t)) t} ∈ 𝓝 (0:ℂ) := by
    change ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 → _
    simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using hreg
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ ball (0:ℂ) ε :=
    (show ∀ᶠ t in 𝓝 (0:ℂ), t ∈ ball (0:ℂ) ε from ball_mem_nhds (0:ℂ) hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨t₁,ht₁,ht₁ne⟩ := (hb.and (show ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ 0 from self_mem_nhdsWithin)).exists
  have h₁ := hsub ht₁ ht₁ne
  let p : ResolvedLevel f x := torusState f x ⟨(u t₁,z t₁),h₁.1,h₁.2.1,h₁.2.2.2.2.1⟩
  have hp : p.val ∈ torusSource := torusReconstruct_source f (u t₁,z t₁) ⟨h₁.1,h₁.2.1⟩
  let a : ℂ → ResolvedLevel f x := fun t => G.globalAct (t-t₁) p
  have ha : Continuous a := G.global_continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  obtain ⟨hmu,hmz⟩ := level_action_meromorphic f x hx G hG p
  have hau : MeromorphicOn (fun t => (torusCoord (a t).val).1) univ := by
    intro t _
    exact (hmu (t-t₁) (mem_univ _)).comp_analyticAt (g := fun s : ℂ => s-t₁) (x := t) (by fun_prop)
  have haz : MeromorphicOn (fun t => (torusCoord (a t).val).2) univ := by
    intro t _
    exact (hmz (t-t₁) (mem_univ _)).comp_analyticAt (g := fun s : ℂ => s-t₁) (x := t) (by fun_prop)
  have haD : ∀ s, (a s).val ∈ torusSource → HasDerivAt (fun t => torusCoord (a t).val)
      (torusVelocity f (torusCoord (a s).val)) s := by
    intro s hs
    exact (level_action_torus_deriv f x hx G hG p (s-t₁) hs).comp_sub_const s t₁
  have hreg₁ : ∀ᶠ t in 𝓝 t₁, u t ≠ 0 ∧ z t ≠ 0 ∧ AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t ∧
      D f (u t) (z t) = (4*x:ℂ) ∧ HasDerivAt (fun s => (u s,z s))
        (torusVelocity f (u t,z t)) t := by
    filter_upwards [isOpen_ball.mem_nhds ht₁,eventually_ne_nhds ht₁ne] with t ht hn
    exact hsub ht hn
  have hshift : Tendsto (fun h : ℂ => h+t₁) (𝓝 0) (𝓝 t₁) := by
    have hc : Continuous (fun h : ℂ => h+t₁) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.continuousAt.tendsto (x := (0:ℂ))
  have hα : ∀ᶠ h in 𝓝 (0:ℂ), HasDerivAt (fun k => (u (k+t₁),z (k+t₁)))
      (torusVelocity f (u (h+t₁),z (h+t₁))) h := by
    filter_upwards [hshift.eventually hreg₁] with h hh
    exact hh.2.2.2.2.2.comp_add_const h t₁
  have hβstay : ∀ᶠ h in 𝓝 (0:ℂ), (G.globalAct h p).val ∈ torusSource := by
    have hc : Continuous (fun h : ℂ => (G.globalAct h p).val) := continuous_subtype_val.comp
      (G.global_continuous.comp (continuous_id.prodMk continuous_const))
    have ht : Tendsto (fun h : ℂ => (G.globalAct h p).val) (𝓝 0) (𝓝 p.val) := by
      simpa only [G.global_zero] using hc.continuousAt.tendsto (x := (0:ℂ))
    exact ht.eventually (torusSource_open.mem_nhds hp)
  have hβ : ∀ᶠ h in 𝓝 (0:ℂ), HasDerivAt (fun k => torusCoord (G.globalAct k p).val)
      (torusVelocity f (torusCoord (G.globalAct h p).val)) h :=
    hβstay.mono fun h hh => level_action_torus_deriv f x hx G hG p h hh
  have he0 : (u (0+t₁),z (0+t₁)) = torusCoord (G.globalAct 0 p).val := by
    rw [G.global_zero,zero_add]
    rfl
  have hV : AnalyticAt ℂ (torusVelocity f) (u (0+t₁),z (0+t₁)) := by
    simpa only [zero_add] using torusVelocity_analytic f (u t₁,z t₁) ⟨h₁.1,h₁.2.1⟩
  have he := local_complex_ode_unique (torusVelocity f)
    (fun h => (u (h+t₁),z (h+t₁))) (fun h => torusCoord (G.globalAct h p).val) hV hα hβ he0
  have hback : Tendsto (fun t : ℂ => t-t₁) (𝓝 t₁) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ => t-t₁) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.continuousAt.tendsto (x := t₁)
  have he₁ : (fun t => torusCoord (a t).val) =ᶠ[𝓝 t₁] (fun t => (u t,z t)) := by
    filter_upwards [hback.eventually he] with t ht
    simpa only [sub_add_cancel] using ht.symm
  have hum : MeromorphicOn u (ball (0:ℂ) ε) := by
    intro t ht
    by_cases h : t=0
    · simpa only [h] using hu
    · exact (hsub ht h).2.2.1.meromorphicAt
  have hzm : MeromorphicOn z (ball (0:ℂ) ε) := by
    intro t ht
    by_cases h : t=0
    · simpa only [h] using hz
    · exact (hsub ht h).2.2.2.1.meromorphicAt
  refine ⟨a,ha,hau,haz,haD,?_,?_⟩
  · exact meromorphic_germ_propagation _ _ (ball (0:ℂ) ε) (convex_ball _ _).isPreconnected
      (fun t _ => hau t (mem_univ t)) hum t₁ 0 ht₁ (mem_ball_self hε)
      ((he₁.filter_mono nhdsWithin_le_nhds).mono fun t ht => congrArg Prod.fst ht)
  · exact meromorphic_germ_propagation _ _ (ball (0:ℂ) ε) (convex_ball _ _).isPreconnected
      (fun t _ => haz t (mem_univ t)) hzm t₁ 0 ht₁ (mem_ball_self hε)
      ((he₁.filter_mono nhdsWithin_le_nhds).mono fun t ht => congrArg Prod.snd ht)

end HarperSquare.ProveFlow
