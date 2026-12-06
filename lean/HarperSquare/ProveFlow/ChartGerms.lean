import HarperSquare.ProveFlow.LevelOverlap
import HarperSquare.ProveFlow.ChannelPath

/-! Proposition 7.2, Step 3: compare the five local solution germs on their
ordinary overlaps, then apply the finite-chart proof of Lemma 6.4(i). -/
noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem sphereValue_sphereInv_coe (z : ℂ) : sphereValue (sphereInv (z : OnePoint ℂ)) = z⁻¹ := by
  by_cases hz : z=0
  · subst z
    rw [sphereInv_zero,sphereValue_infty,inv_zero]
  · rw [sphereInv_coe z hz,sphereValue_coe]

theorem stopInfinityReconstruct_torusCoord (f : Flux) (q : StopAmbient) :
    torusCoord (stopInfinityReconstruct f q) = stopInfinityTorus q := by
  change (sphereValue (sphereInv (q.1 : OnePoint ℂ)),sphereValue (q.2.1 : OnePoint ℂ)) = (q.1⁻¹,q.2.1)
  rw [sphereValue_sphereInv_coe,sphereValue_coe]

theorem stopZeroReconstruct_torusCoord (f : Flux) (q : StopAmbient) :
    torusCoord (stopZeroReconstruct f q) = stopZeroTorus f q := rfl

theorem channelReconstruct_torusCoord (f : Flux) (c : Bool) (q : ℂ × ℂ) :
    torusCoord (channelReconstruct f c q) = channelTorus c q := by
  cases c
  · change (q.1,sphereValue (sphereInv ((r q.1/q.2:ℂ) : OnePoint ℂ))) = (q.1,q.2/r q.1)
    rw [sphereValue_sphereInv_coe,inv_div]
  · rfl

theorem torus_local_unique_pair (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ torusSource) (a : ℂ → ResolvedLevel f x) (ha0 : a 0 = p)
    (hstay : ∀ᶠ t in 𝓝 (0:ℂ), (a t).val ∈ torusSource)
    (hD : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => torusCoord (a s).val)
      (torusVelocity f (torusCoord (a t).val)) t) :
    a =ᶠ[𝓝 (0:ℂ)] (fun t => (torusGermChart f x).localFlow t p) := by
  apply germ_chart_local_unique (torusGermChart f x) p hp a ha0 hstay
  change ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => pairCoordinates.symm (torusCoord (a s).val))
    (pairCoordinates.symm (torusVelocity f (pairCoordinates (pairCoordinates.symm (torusCoord (a t).val))))) t
  simp only [pairCoordinates.apply_symm_apply]
  filter_upwards [hD] with t ht
  exact pairCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht

theorem chart_germ_agrees_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Flux) (x : ℝ) (C : GermChart (ResolvedLevel f x))
    (e : (Fin C.dim → ℂ) ≃L[ℂ] E) (c : ResolvedLevel f x → E) (V : E → E) (ψ : E → ℂ × ℂ)
    (hc : ∀ p, C.coord p = e.symm (c p)) (hV : ∀ y, C.field y = e.symm (V (e y)))
    (hobs : ∀ p ∈ C.source, torusCoord p.val = ψ (c p))
    (hpush : ∀ (a : ℂ → ResolvedLevel f x) (t : ℂ), a t ∈ C.source → (a t).val ∈ torusSource →
      HasDerivAt (fun s => c (a s)) (V (c (a t))) t →
      HasDerivAt (fun s => ψ (c (a s))) (torusVelocity f (ψ (c (a t)))) t)
    (p : ResolvedLevel f x) (hp : p ∈ C.source) (htorus : p.val ∈ torusSource) :
    (fun t => C.localFlow t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (torusGermChart f x).localFlow t p) := by
  let a : ℂ → ResolvedLevel f x := fun t => C.localFlow t p
  have ha0 : a 0 = p := germ_chart_local_zero C p hp
  have hac : ContinuousAt a 0 := germ_chart_local_continuousAt C p hp
  have hat : Tendsto a (𝓝 (0:ℂ)) (𝓝 p) := by simpa only [ha0] using hac.tendsto
  have hast : Tendsto (fun t => (a t).val) (𝓝 (0:ℂ)) (𝓝 p.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hat
  have hstay := germ_chart_local_stay C p hp
  have htor : ∀ᶠ t in 𝓝 (0:ℂ), (a t).val ∈ torusSource :=
    hast.eventually (torusSource_open.mem_nhds htorus)
  have hDE : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => c (a s)) (V (c (a t))) t := by
    have hd := germ_chart_local_deriv_equiv C e p hp
    simpa only [hc,hV,e.apply_symm_apply] using hd
  have heq : (fun t => torusCoord (a t).val) =ᶠ[𝓝 (0:ℂ)] (fun t => ψ (c (a t))) :=
    hstay.mono fun t ht => hobs (a t) ht
  have hDT : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => torusCoord (a s).val)
      (torusVelocity f (torusCoord (a t).val)) t := by
    filter_upwards [hstay,htor,hDE,heq,heq.eventually_nhds] with t hs ht hd he heN
    have hh := hpush a t hs ht hd
    rw [← he] at hh
    exact hh.congr_of_eventuallyEq heN
  exact torus_local_unique_pair f x p htorus a ha0 htor hDT

theorem stopInfinity_germ_agrees_torus (f : Flux) (x : ℝ) (hx : |x| < 1)
    (p : ResolvedLevel f x) (hp : p.val ∈ stopInfinitySource) (htorus : p.val ∈ torusSource) :
    (fun t => (stopInfinityGermChart f x hx).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => (torusGermChart f x).localFlow t p) := by
  apply chart_germ_agrees_torus f x (stopInfinityGermChart f x hx) tripleCoordinates
    (fun p => stopInfinityCoord p.val) (resolvedStopVelocity f) stopInfinityTorus
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ p hp htorus
  · intro p hp
    have hh := congrArg torusCoord (stopInfinity_reconstruction_on_level f x p hp)
    rw [stopInfinityReconstruct_torusCoord] at hh
    exact hh.symm
  · intro a t hs ht hd
    have hq := stopInfinityCoord_mem (a t).val hs
    have hF := stopInfinity_constraint_on_level f x (a t) hs
    have hv : (stopInfinityCoord (a t).val).1 ≠ 0 := by
      intro hv
      have hh := congrFun (stopInfinity_reconstruction_on_level f x (a t) hs) (0:Fin 6)
      change sphereInv (((stopInfinityCoord (a t).val).1:ℂ) : OnePoint ℂ) = (a t).val 0 at hh
      rw [hv,sphereInv_zero] at hh
      exact ht.1 hh.symm
    simpa only [one_smul] using stopInfinity_path_push f
      (fun s => stopInfinityCoord (a s).val) t 1 hq hv hF (by simpa only [one_smul] using hd)

theorem stopZero_germ_agrees_torus (f : Flux) (x : ℝ) (hx : |x| < 1)
    (p : ResolvedLevel f x) (hp : p.val ∈ stopZeroSource) (htorus : p.val ∈ torusSource) :
    (fun t => (stopZeroGermChart f x hx).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => (torusGermChart f x).localFlow t p) := by
  apply chart_germ_agrees_torus f x (stopZeroGermChart f x hx) tripleCoordinates
    (fun p => stopZeroCoord f p.val) (fun q => -resolvedStopVelocity f q) (stopZeroTorus f)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ p hp htorus
  · intro p hp
    have hh := congrArg torusCoord (stopZero_reconstruction_on_level f x p hp)
    rw [stopZeroReconstruct_torusCoord] at hh
    exact hh.symm
  · intro a t hs ht hd
    exact stopZero_path_push f (fun s => stopZeroCoord f (a s).val) t
      (stopZeroCoord_mem f (a t).val hs) ht.2.2.1 (stopZero_constraint_on_level f x (a t) hs) hd

theorem channel_germ_agrees_torus (f : Flux) (x : ℝ) (c : Bool)
    (p : ResolvedLevel f x) (hp : p.val ∈ channelSource f c) (htorus : p.val ∈ torusSource) :
    (fun t => (channelGermChart f x c).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => (torusGermChart f x).localFlow t p) := by
  apply chart_germ_agrees_torus f x (channelGermChart f x c) pairCoordinates
    (fun p => channelCoord c p.val) (channelVelocity f c) (channelTorus c)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ p hp htorus
  · intro p hp
    have hh := congrArg torusCoord (channel_reconstruction_on_level f x c p hp)
    rw [channelReconstruct_torusCoord] at hh
    exact hh.symm
  · intro a t hs ht hd
    have hh := congrArg torusCoord (channel_reconstruction_on_level f x c (a t) hs)
    rw [channelReconstruct_torusCoord] at hh
    have hz : (channelTorus c (channelCoord c (a t).val)).2 ≠ 0 := by
      rw [hh]
      exact ht.2.2.2
    have hr : r (channelCoord c (a t).val).1 ≠ 0 := by
      intro hzero
      apply hz
      cases c <;> simp only [channelTorus,Bool.false_eq_true,ite_false,ite_true,hzero,zero_div,div_zero]
    exact channel_path_push f c (fun s => channelCoord c (a s).val) t
      (channelCoord_mem f c (a t).val hs) hr hd

theorem levelCharts_agree_torus (f : Flux) (x : ℝ) (hx : |x| < 1) (j : Fin 5)
    (p : ResolvedLevel f x) (hp : p ∈ (levelCharts f x hx j).source) (htorus : p.val ∈ torusSource) :
    (fun t => (levelCharts f x hx j).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => (torusGermChart f x).localFlow t p) := by
  fin_cases j
  · filter_upwards [] with t
    rfl
  · exact stopInfinity_germ_agrees_torus f x hx p hp htorus
  · exact stopZero_germ_agrees_torus f x hx p hp htorus
  · exact channel_germ_agrees_torus f x true p hp htorus
  · exact channel_germ_agrees_torus f x false p hp htorus

theorem levelCharts_agree (f : Flux) (x : ℝ) (hx : |x| < 1) (i j : Fin 5)
    (p : ResolvedLevel f x) (hi : p ∈ (levelCharts f x hx i).source) (hj : p ∈ (levelCharts f x hx j).source) :
    (fun t => (levelCharts f x hx i).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => (levelCharts f x hx j).localFlow t p) := by
  by_cases hij : i=j
  · subst j
    filter_upwards [] with t
    rfl
  have ht := levelCharts_distinct_overlap_torus f x hx i j p hij hi hj
  exact (levelCharts_agree_torus f x hx i p hi ht).trans (levelCharts_agree_torus f x hx j p hj ht).symm

/-- Proposition 7.2, Step 3: the compact level and the compatible local
Hamiltonian charts give its complete complex elapsed-time action by exactly
the finite-chart shrinking and subdivision argument of Lemma 6.4(i). -/
theorem complete_level_action (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    ∃ G : UniformLocalComplexFlow (ResolvedLevel f x), ∀ j p, p ∈ (levelCharts f x hx.2 j).source →
      (fun t => G.globalAct t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (levelCharts f x hx.2 j).localFlow t p) :=
  global_uniform_flow_from_germ_charts 5 (levelCharts f x hx.2) (levelCharts_cover f x hx)
    (levelCharts_agree f x hx.2)

end HarperSquare.ProveFlow
