import HarperSquare.PoissonSteps.TwoRowFlow

/-! Example 7.4: start the actual level flow at the physical
resolved stop (v,z,E)=(0,i,2 sqrt(1+x)). Proposition 7.2 supplies its
global continuation; the reciprocal cotangent T=v/sqrt(1+x) has data (0,1). -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint ProveFlow StopProofs

theorem physical_half_germ {f : Flux} (hq : f.q=2)
    (hP : P f=X^2-C 4) (x : ℝ) (hx : 0 < |x| ∧ |x|<1) :
    ∃ Γ : CompleteLevelOrbit f x,
      let c : ℂ → ℂ := fun t => (Real.sqrt (1+x):ℂ)*Γ.u t
      let T := ExampleProofs.normalizedInverse c
      AnalyticAt ℂ T 0 ∧ T 0=0 ∧ HasDerivAt T 1 0 := by
  let s : ℂ := Real.sqrt (1+x)
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx.2).1])).ne'
  have hs2 : s^2=1+(x:ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0≤1+x by linarith [(abs_lt.mp hx.2).1])
  let q : StopAmbient := (0,Complex.I,2*s)
  have hqD : q∈stopAmbientDomain := by simp [q,stopAmbientDomain]
  have hqF : stopConstraint q=0 := by simp [q,stopConstraint,Complex.inv_I]
  have hqT : resolvedTrace f q=(4*x:ℂ) := by
    rw [show q=(0,Complex.I,2*s) from rfl,resolvedTrace_zero f _ _ (Or.inl rfl),hP]
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      Complex.ofRealHom_eq_coe,Complex.ofReal_ofNat,eval_sub,eval_pow,eval_X,eval_C]
    linear_combination 4*hs2
  have hV : (resolvedStopVelocity f q).1=s := by
    have hE : traceE f q=4*s := by
      rw [show q=(0,Complex.I,2*s) from rfl,traceE_zero f _ _ (Or.inl rfl),hP]
      norm_num [Polynomial.derivative_sub,Polynomial.derivative_pow] <;> ring
    simp only [resolvedStopVelocity,q,hq,Nat.cast_ofNat,zero_pow (by decide : 2≠0),
      zero_mul,zero_add,add_zero,one_mul,Complex.inv_I,neg_sq,Complex.I_sq] at *
    rw [hE]
    ring_nf
    simp [Complex.I_sq]
  obtain ⟨α,hα0,hα,hne⟩ := resolved_stop_local_solution f x hx.2 q hqD hqF hqT
  have hαa : AnalyticAt ℂ α 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hα.mono fun t ht => ht.2.2.2.differentiableAt)
  have hva : AnalyticAt ℂ (fun t => (α t).1) 0 := analyticAt_fst.comp hαa
  have hza : AnalyticAt ℂ (fun t => (α t).2.1) 0 :=
    analyticAt_fst.comp (analyticAt_snd.comp hαa)
  have hv0 : (α 0).1=0 := by rw [hα0]
  have hvd : HasDerivAt (fun t => (α t).1) s 0 := by
    have hd := (hasFDerivAt_fst (𝕜:=ℂ) (p:=α 0)).comp_hasDerivAt 0 hα.self_of_nhds.2.2.2
    change HasDerivAt (fun t => (α t).1) (resolvedStopVelocity f (α 0)).1 0 at hd
    rw [hα0,hV] at hd
    exact hd
  have hγ : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      HasDerivAt (fun t => stopInfinityTorus (α t))
        (flowVelocity f (stopInfinityTorus (α t))) t := by
    filter_upwards [hα.filter_mono nhdsWithin_le_nhds,hne] with t ht hn
    have hd := stopInfinity_path_push f α t 1 ht.1 hn ht.2.1
      (by simpa only [one_smul] using ht.2.2.2)
    simpa only [one_smul,stopInfinityTorus,flowVelocity,
      torusVelocity_eq f _ _ (inv_ne_zero hn) ht.1.1] using! hd
  let germ : LevelGerm f x := {
    u := fun t => (α t).1⁻¹
    z := fun t => (α t).2.1
    u_meromorphic := hva.meromorphicAt.inv
    z_meromorphic := hza.meromorphicAt
    regular := by
      filter_upwards [hα.filter_mono nhdsWithin_le_nhds,hne,hγ,
        hαa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t ht hn hd ha
      have he := resolved_stop_constraint_energy (α t) ht.1 hn ht.2.1
      have hlev : D f (α t).1⁻¹ (α t).2.1=(4*x:ℂ) := by
        rw [D_resolvedTrace f _ _ (inv_ne_zero hn) ht.1.1]
        simpa only [inv_inv,←he] using ht.2.2.1
      refine ⟨inv_ne_zero hn,ht.1.1,(analyticAt_fst.comp ha).inv hn,
        analyticAt_fst.comp (analyticAt_snd.comp ha),hlev,?_,?_⟩
      · simpa only [Function.comp_def,stopInfinityTorus] using!
          (hasFDerivAt_fst (𝕜:=ℂ) (p:=stopInfinityTorus (α t))).comp_hasDerivAt t hd
      · simpa only [Function.comp_def,stopInfinityTorus] using!
          (hasFDerivAt_snd (𝕜:=ℂ) (p:=stopInfinityTorus (α t))).comp_hasDerivAt t hd
    moving := by
      rintro ⟨a,b,he⟩
      have hvconst : (fun t => (α t).1) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => a⁻¹) := by
        filter_upwards [he] with t ht
        have hh := congrArg (fun p : ℂ × ℂ => p.1⁻¹) ht
        simpa only [inv_inv] using hh
      have hn := hvd.eventually_ne hs (c:=a⁻¹)
      obtain ⟨t,ht,hn⟩ := (hvconst.and hn).exists
      exact hn ht }
  obtain ⟨Γ,hΓu,hΓz⟩ := complete_level_flow f x hx germ
  let c : ℂ → ℂ := fun t => s*Γ.u t
  let T := ExampleProofs.normalizedInverse c
  have hTn : MeromorphicNFOn T univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hcm : MeromorphicOn c univ := by
    intro t ht; exact analyticAt_const.meromorphicAt.mul (Γ.u_meromorphic.meromorphicOn t ht)
  have hTa : AnalyticAt ℂ (fun t => (α t).1/s) 0 := hva.div_const
  have hmatch : T =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (α t).1/s) := by
    filter_upwards [Γ.torus_dense 0,hΓu,hne] with t ht hu hn
    have hca : AnalyticAt ℂ c t := analyticAt_const.mul ht.2.2.2.1
    rw [show T t=(c t)⁻¹ from
      ExampleProofs.normalizedInverse_regular_value c hcm t hca (mul_ne_zero hs ht.1)]
    change (s*Γ.u t)⁻¹=_
    change Γ.u t=(α t).1⁻¹ at hu
    rw [hu]; field_simp [hs,hn]
  have hmatchN : T =ᶠ[𝓝 (0:ℂ)] (fun t => (α t).1/s) :=
    ((hTn (mem_univ _)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hTa.meromorphicNFAt).mp hmatch
  refine ⟨Γ,hTa.congr hmatchN.symm,?_,?_⟩
  · simpa only [hv0,zero_div] using hmatchN.eq_of_nhds
  · have hd : HasDerivAt (fun t => (α t).1/s) 1 0 := by simpa only [div_self hs] using hvd.div_const s
    exact hd.congr_of_eventuallyEq hmatchN

end HarperSquare.PoissonSteps
