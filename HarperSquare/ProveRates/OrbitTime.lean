import HarperSquare.ProveRates.OrbitAnalytic

/-! Proposition 8.1 Step 3, with the resolved orbit of Proposition 7.3:
local primitives agree with the real elapsed-time integral, their inverses
are real on real time, and meromorphic uniqueness continues the local curve.
The period helpers retain equality of coordinate germs at the channel poles.
The final two lemmas apply Step 2's velocity identity to the holomorphic
time chart, producing the moving solution germ used in Step 3. -/
noncomputable section
open scoped Topology
open Set Metric Filter
namespace HarperSquare.Preprint

lemma local_eq_of_equal_derivatives (F G : ℝ → ℂ) (a : ℝ) (h0 : F a = G a)
    (hd : ∀ᶠ s in 𝓝 a, HasDerivAt (fun t => F t-G t) 0 s) : F =ᶠ[𝓝 a] G := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hd
  let D : ℝ → ℂ := fun t => F t-G t
  have hD (s : ℝ) (hs : s ∈ ball a r) : HasDerivAt D 0 s :=
    hball (by simpa only [mem_ball] using hs)
  have hDiff : DifferentiableOn ℝ D (ball a r) := fun s hs => (hD s hs).differentiableAt.differentiableWithinAt
  have hDer : Set.EqOn (deriv D) 0 (ball a r) := fun s hs => (hD s hs).deriv
  filter_upwards [ball_mem_nhds a hr] with s hs
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected hDiff hDer hs (mem_ball_self hr)
  change F s-G s = F a-G a at he
  rw [h0,sub_self] at he
  exact sub_eq_zero.mp he

lemma real_primitive_agreement (S H : ℂ → ℂ) (h τ : ℝ → ℝ) (a : ℝ)
    (hS0 : S a = (τ a:ℂ))
    (hSD : ∀ᶠ s in 𝓝 (a:ℂ), HasDerivAt S (H s) s)
    (hH : (fun b : ℝ => H b) =ᶠ[𝓝 a] (fun b => (h b:ℂ)))
    (hτD : ∀ b, HasDerivAt τ (h b) b) :
    (fun b : ℝ => S b) =ᶠ[𝓝 a] (fun b => (τ b:ℂ)) := by
  -- Proposition 8.1 Step 3: the local holomorphic primitive restricts to
  -- the globally increasing real elapsed-time integral.
  apply local_eq_of_equal_derivatives _ _ a hS0
  have hm : Tendsto Complex.ofReal (𝓝 a) (𝓝 (a:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [hm.eventually hSD,hH] with b hSb hHb
  have hS := hSb.comp_ofReal
  rw [hHb] at hS
  have hT := (hτD b).ofReal_comp
  simpa only [Pi.sub_apply,sub_self] using! hS.sub hT

lemma inverse_real_agreement (S A : ℂ → ℂ) (τ : ℝ ≃o ℝ) (a : ℝ)
    (hτ0 : τ a = 0)
    (hLeft : ∀ᶠ s in 𝓝 (a:ℂ), A (S s) = s)
    (hSreal : (fun b : ℝ => S b) =ᶠ[𝓝 a] (fun b => (τ b:ℂ))) :
    (fun t : ℝ => A t) =ᶠ[𝓝 (0:ℝ)] (fun t => (τ.symm t:ℂ)) := by
  have hInv0 : τ.symm 0 = a := by rw [← hτ0,τ.symm_apply_apply]
  have hm : Tendsto τ.symm (𝓝 (0:ℝ)) (𝓝 a) := by
    have hc : ContinuousAt τ.symm (0:ℝ) := τ.symm.continuous.continuousAt
    simpa only [hInv0] using hc.tendsto
  have hmC : Tendsto (fun t : ℝ => (τ.symm t:ℂ)) (𝓝 (0:ℝ)) (𝓝 (a:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  filter_upwards [hm.eventually hSreal,hmC.eventually hLeft] with t ht hs
  have he : S (τ.symm t) = (t:ℂ) := by simpa only [τ.apply_symm_apply] using ht
  rw [he] at hs
  exact hs

lemma quasiperiod_integer (τ : ℝ → ℝ) (L P : ℝ)
    (hp : ∀ a, τ (a+L) = τ a+P) : ∀ n : ℤ, ∀ a : ℝ,
      τ (a+(n:ℝ)*L) = τ a+(n:ℝ)*P := by
  have hn (n : ℕ) : ∀ a : ℝ, τ (a+(n:ℝ)*L) = τ a+(n:ℝ)*P := by
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      push_cast
      rw [show a+((n:ℝ)+1)*L = (a+(n:ℝ)*L)+L by ring,hp,ih]
      ring
  intro n a
  cases n with
  | ofNat n => change τ (a+(n:ℝ)*L) = τ a+(n:ℝ)*P
               exact hn n a
  | negSucc n =>
    have hh := hn (n+1) (a-((n+1:ℕ):ℝ)*L)
    rw [sub_add_cancel] at hh
    have he : a+((Int.negSucc n:ℤ):ℝ)*L = a-((n+1:ℕ):ℝ)*L := by push_cast; ring
    rw [he]
    push_cast at hh ⊢
    linarith

lemma real_clock_analytic (τ : ℝ → ℝ) (h : ℝ → ℝ)
    (hd : ∀ b, HasDerivAt τ (h b) b)
    (hloc : ∀ a : ℝ, ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a ≠ 0 ∧
      (fun b : ℝ => H b) =ᶠ[𝓝 a] (fun b => (h b:ℂ))) :
    ∀ a, AnalyticAt ℝ (fun b => (τ b:ℂ)) a := by
  intro a
  obtain ⟨H,hH,hHn,he⟩ := hloc a
  obtain ⟨S,A,hS,hS0,_,_,_,hSD,_,_,_⟩ := analytic_elapsed_inverse H a hH hHn
  let Q : ℂ → ℂ := fun z => S z+(τ a:ℂ)
  have hQ : AnalyticAt ℂ Q a := hS.add analyticAt_const
  have hQ0 : Q a = (τ a:ℂ) := by simp [Q,hS0]
  have hQD : ∀ᶠ s in 𝓝 (a:ℂ), HasDerivAt Q (H s) s := by
    filter_upwards [hSD] with s hs
    exact hs.add_const _
  have hQr := real_primitive_agreement Q H h τ a hQ0 hQD he hd
  exact (hQ.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt a) rfl).congr hQr

lemma meromorphic_real_continuation (F G : ℝ → ℂ)
    (hF : ∀ a, MeromorphicAt F a) (hG : ∀ a, MeromorphicAt G a) (a : ℝ)
    (he : F =ᶠ[𝓝[≠] a] G) : ∀ b, F =ᶠ[𝓝[≠] b] G := by
  have hm : MeromorphicOn (F-G) (univ : Set ℝ) := fun b _ => (hF b).sub (hG b)
  have ht : meromorphicOrderAt (F-G) a = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he] with b hb
    simp [hb]
  intro b
  have hb := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ a) (mem_univ b) ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hb] with t ht
  exact sub_eq_zero.mp ht

lemma meromorphic_clock_point (F : ℂ → ℂ) (Z : ℝ → ℂ) (τ : ℝ ≃o ℝ) (a : ℝ)
    (hF : MeromorphicNFAt F (τ a:ℂ)) (hZ : ContinuousAt Z a)
    (he : (fun b : ℝ => F (τ b)) =ᶠ[𝓝[≠] a] Z) :
    AnalyticAt ℂ F (τ a:ℂ) ∧ F (τ a) = Z a := by
  have hi : Tendsto τ.symm (𝓝[≠] (τ a)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [τ.symm_apply_apply] using
        (τ.symm.continuous.continuousAt (x := τ a)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [mem_compl_iff,mem_singleton_iff,OrderIso.symm_apply_eq] using ht
  have hz : ContinuousAt (fun t => Z (τ.symm t)) (τ a) := by
    have hc : ContinuousAt Z (τ.symm (τ a)) := by simpa only [τ.symm_apply_apply] using hZ
    exact hc.comp (f := τ.symm) τ.symm.continuous.continuousAt
  have he' : (fun t : ℝ => F t) =ᶠ[𝓝[≠] (τ a)] (fun t => Z (τ.symm t)) := by
    filter_upwards [hi.eventually he] with t ht
    simpa only [τ.apply_symm_apply] using ht
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] (τ a), ‖F t‖ ≤ ‖Z a‖+1 := by
    have hh := hz.norm.eventually (gt_mem_nhds (by linarith : ‖Z (τ.symm (τ a))‖ < ‖Z (τ.symm (τ a))‖+1))
    filter_upwards [he',hh.filter_mono nhdsWithin_le_nhds] with t ht hs
    rw [ht]
    simpa only [τ.symm_apply_apply] using hs.le
  have ha := meromorphicNF_analytic_of_real_bound F (τ a) (‖Z a‖+1) hF hb
  have hc : ContinuousAt (fun b : ℝ => F (τ b)) a :=
    ha.continuousAt.comp (f := fun b : ℝ => (τ b:ℂ)) (Complex.continuous_ofReal.comp τ.continuous).continuousAt
  have hefull := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hZ).mp he
  exact ⟨ha,hefull.self_of_nhds⟩
lemma rotation_period_values (f : Flux) (x : ℝ) (Γ : RotationCircle f x) :
    Γ.orbit.u Γ.T = Γ.orbit.u 0 ∧ Γ.orbit.z Γ.T = Γ.orbit.z 0 := by
  have he := Γ.orbit_period 0
  have hu : (fun t : ℂ => Γ.orbit.u (t+Γ.T)) =ᶠ[𝓝[≠] (0:ℂ)] Γ.orbit.u := by
    filter_upwards [he] with t ht using congrArg Prod.fst ht
  have hz : (fun t : ℂ => Γ.orbit.z (t+Γ.T)) =ᶠ[𝓝[≠] (0:ℂ)] Γ.orbit.z := by
    filter_upwards [he] with t ht using congrArg Prod.snd ht
  have hU : MeromorphicNFAt (fun t : ℂ => Γ.orbit.u (t+Γ.T)) 0 := by
    exact (Γ.orbit.u_meromorphic (mem_univ (0+(Γ.T:ℂ)))).comp_analyticAt (g := fun t : ℂ => t+Γ.T) (x := 0) (by fun_prop)
  have hZ : MeromorphicNFAt (fun t : ℂ => Γ.orbit.z (t+Γ.T)) 0 := by
    exact (Γ.orbit.z_meromorphic (mem_univ (0+(Γ.T:ℂ)))).comp_analyticAt (g := fun t : ℂ => t+Γ.T) (x := 0) (by fun_prop)
  have heU := (hU.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (Γ.orbit.u_meromorphic (mem_univ 0))).mp hu
  have heZ := (hZ.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (Γ.orbit.z_meromorphic (mem_univ 0))).mp hz
  exact ⟨by simpa only [zero_add] using heU.self_of_nhds,by simpa only [zero_add] using heZ.self_of_nhds⟩

lemma rotation_real_return (f : Flux) (x : ℝ) (Γ : RotationCircle f x) (P : ℝ)
    (he : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      Γ.orbit.u (t+P) = Γ.orbit.u t ∧ Γ.orbit.z (t+P) = Γ.orbit.z t) :
    ∃ n : ℤ, P = n*Γ.T := by
  have hU : MeromorphicAt (fun t : ℂ => Γ.orbit.u (t+P)) (0:ℂ) :=
    (Γ.orbit.u_meromorphic (mem_univ (0+(P:ℂ)))).meromorphicAt.comp_analyticAt (g := fun t : ℂ => t+P) (x := 0) (by fun_prop)
  have hZ : MeromorphicAt (fun t : ℂ => Γ.orbit.z (t+P)) (0:ℂ) :=
    (Γ.orbit.z_meromorphic (mem_univ (0+(P:ℂ)))).meromorphicAt.comp_analyticAt (g := fun t : ℂ => t+P) (x := 0) (by fun_prop)
  have heU := meromorphic_real_germ (fun t : ℂ => Γ.orbit.u (t+P)) Γ.orbit.u 0 hU
    (Γ.orbit.u_meromorphic (mem_univ 0)).meromorphicAt (by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      simpa only [Complex.ofReal_add] using ht.1)
  have heZ := meromorphic_real_germ (fun t : ℂ => Γ.orbit.z (t+P)) Γ.orbit.z 0 hZ
    (Γ.orbit.z_meromorphic (mem_univ 0)).meromorphicAt (by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      simpa only [Complex.ofReal_add] using ht.2)
  obtain ⟨n,hn⟩ := Γ.simple P 0 (by
    filter_upwards [heU,heZ] with t ht hs
    simpa only [Complex.ofReal_zero,add_zero] using Prod.ext ht hs)
  exact ⟨n,by simpa only [sub_zero] using hn⟩

lemma positive_mutual_integer_multiples (P T : ℝ) (hP : 0 < P) (hT : 0 < T)
    (hn : ∃ n : ℤ, P = n*T) (hm : ∃ m : ℤ, T = m*P) : P = T := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨m,hm⟩ := hm
  have hnp : (0:ℝ) < n := by nlinarith
  have hmp : (0:ℝ) < m := by nlinarith
  have hnZ : (0:ℤ) < n := by exact_mod_cast hnp
  have hmZ : (0:ℤ) < m := by exact_mod_cast hmp
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  nlinarith
lemma complex_flow_identity (f : Flux) (x a : ℝ) (U Z H : ℂ → ℂ)
    (hU : AnalyticAt ℂ U a) (hZ : AnalyticAt ℂ Z a) (hH : AnalyticAt ℂ H a)
    (hu : U a ≠ 0) (hz : Z a ≠ 0)
    (hr : ∀ᶠ b : ℝ in 𝓝 a,
      D f (U b) (Z b) = (4*x:ℂ) ∧
      HasDerivAt (fun c : ℝ => U c) (H b*(flowVelocity f (U b,Z b)).1) b ∧
      HasDerivAt (fun c : ℝ => Z c) (H b*(flowVelocity f (U b,Z b)).2) b) :
    ∀ᶠ b in 𝓝 (a:ℂ), D f (U b) (Z b) = (4*x:ℂ) ∧
      HasDerivAt U (H b*(flowVelocity f (U b,Z b)).1) b ∧
      HasDerivAt Z (H b*(flowVelocity f (U b,Z b)).2) b := by
  let V : ℂ → ℂ × ℂ := fun b => flowVelocity f (U b,Z b)
  have hV : AnalyticAt ℂ V a :=
    (flowVelocity_analytic f (U a,Z a) hu hz).comp_of_eq (f := fun b : ℂ => (U b,Z b)) (hU.prod hZ) rfl
  have hV1 : AnalyticAt ℂ (fun b => (V b).1) a := analyticAt_fst.comp hV
  have hV2 : AnalyticAt ℂ (fun b => (V b).2) a := analyticAt_snd.comp hV
  have hD : AnalyticAt ℂ (fun b => D f (U b) (Z b)) a :=
    (D_pair_analytic f (U a,Z a) hu hz).comp_of_eq (f := fun b : ℂ => (U b,Z b)) (hU.prod hZ) rfl
  have hm : Tendsto Complex.ofReal (𝓝 a) (𝓝 (a:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto
  have hde : (fun b : ℝ => deriv U b) =ᶠ[𝓝[≠] a] (fun b => H b*(V b).1) := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds,
      (hm.eventually hU.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with b hb hUb
    exact (hUb.differentiableAt.hasDerivAt.comp_ofReal).unique hb.2.1
  have hze : (fun b : ℝ => deriv Z b) =ᶠ[𝓝[≠] a] (fun b => H b*(V b).2) := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds,
      (hm.eventually hZ.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with b hb hZb
    exact (hZb.differentiableAt.hasDerivAt.comp_ofReal).unique hb.2.2
  have hUe := analytic_real_germ (deriv U) (fun b => H b*(V b).1) a hU.deriv (hH.mul hV1) hde
  have hZe := analytic_real_germ (deriv Z) (fun b => H b*(V b).2) a hZ.deriv (hH.mul hV2) hze
  have hLe := analytic_real_germ (fun b => D f (U b) (Z b)) (fun _ => (4*x:ℂ)) a hD analyticAt_const
    (by filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with b hb using hb.1)
  filter_upwards [hU.eventually_analyticAt,hZ.eventually_analyticAt,hUe,hZe,hLe] with b hUb hZb heU heZ heD
  refine ⟨heD,?_,?_⟩
  · simpa only [heU] using hUb.differentiableAt.hasDerivAt
  · simpa only [heZ] using hZb.differentiableAt.hasDerivAt

lemma analytic_reparametrized_germ (f : Flux) (x a : ℝ) (U Z H A : ℂ → ℂ)
    (hU : AnalyticAt ℂ U a) (hZ : AnalyticAt ℂ Z a) (hH : AnalyticAt ℂ H a)
    (hu : U a ≠ 0) (hz : Z a ≠ 0) (hHn : H a ≠ 0)
    (hA : AnalyticAt ℂ A 0) (hA0 : A 0 = a)
    (hAD : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt A (H (A t))⁻¹ t)
    (hreg : ∀ᶠ b in 𝓝 (a:ℂ), D f (U b) (Z b) = (4*x:ℂ) ∧
      HasDerivAt U (H b*(flowVelocity f (U b,Z b)).1) b ∧
      HasDerivAt Z (H b*(flowVelocity f (U b,Z b)).2) b)
    (hmove : deriv Z a ≠ 0) :
    ∃ g : LevelGerm f x, g.u = U ∘ A ∧ g.z = Z ∘ A ∧
      AnalyticAt ℂ g.u 0 ∧ AnalyticAt ℂ g.z 0 := by
  have hua : AnalyticAt ℂ (U ∘ A) 0 := hU.comp_of_eq hA hA0
  have hza : AnalyticAt ℂ (Z ∘ A) 0 := hZ.comp_of_eq hA hA0
  have hm : Tendsto A (𝓝 (0:ℂ)) (𝓝 (a:ℂ)) := by simpa only [hA0] using hA.continuousAt.tendsto
  have hvel : ∀ᶠ t in 𝓝 (0:ℂ),
      HasDerivAt (U ∘ A) (flowVelocity f (U (A t),Z (A t))).1 t ∧
      HasDerivAt (Z ∘ A) (flowVelocity f (U (A t),Z (A t))).2 t := by
    filter_upwards [hAD,hm.eventually hreg,hm.eventually (hH.continuousAt.eventually_ne hHn)] with t ht hr hn
    have hdU := hr.2.1.comp t ht
    have hdZ := hr.2.2.comp t ht
    have he (v : ℂ) : (H (A t)*v)*(H (A t))⁻¹ = v := by field_simp
    exact ⟨by simpa only [he] using hdU,by simpa only [he] using hdZ⟩
  have hreg' : ∀ᶠ t in 𝓝[≠] (0:ℂ), U (A t) ≠ 0 ∧ Z (A t) ≠ 0 ∧
      AnalyticAt ℂ (U ∘ A) t ∧ AnalyticAt ℂ (Z ∘ A) t ∧
      D f (U (A t)) (Z (A t)) = (4*x:ℂ) ∧
      HasDerivAt (U ∘ A) (flowVelocity f (U (A t),Z (A t))).1 t ∧
      HasDerivAt (Z ∘ A) (flowVelocity f (U (A t),Z (A t))).2 t := by
    have hu0 : (U ∘ A) 0 ≠ 0 := by simpa only [Function.comp_apply,hA0] using hu
    have hz0 : (Z ∘ A) 0 ≠ 0 := by simpa only [Function.comp_apply,hA0] using hz
    filter_upwards [hua.continuousAt.eventually_ne hu0 |>.filter_mono nhdsWithin_le_nhds,
      hza.continuousAt.eventually_ne hz0 |>.filter_mono nhdsWithin_le_nhds,
      hua.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hza.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hm.eventually hreg |>.filter_mono nhdsWithin_le_nhds,
      hvel.filter_mono nhdsWithin_le_nhds] with t ht hs hau haz hr hv
    exact ⟨ht,hs,hau,haz,hr.1,hv.1,hv.2⟩
  have hAD0 := hAD.self_of_nhds
  have hZA : HasDerivAt Z (deriv Z a) (A 0) := by rw [hA0]; exact hZ.differentiableAt.hasDerivAt
  have hzD := hZA.comp 0 (h := A) hAD0
  rw [hA0] at hzD
  have hdne : deriv (Z ∘ A) 0 ≠ 0 := by
    rw [hzD.deriv]
    exact mul_ne_zero hmove (inv_ne_zero hHn)
  have moving : ¬ ∃ c d : ℂ, (fun t => ((U ∘ A) t,(Z ∘ A) t)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (c,d)) := by
    rintro ⟨c,d,he⟩
    have heZ : (Z ∘ A) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => d) := by
      filter_upwards [he] with t ht using congrArg Prod.snd ht
    have heZ' := (hza.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp heZ
    exact hdne (heZ'.deriv_eq.trans (deriv_const _ _))
  let g : LevelGerm f x := {
    u := U ∘ A
    z := Z ∘ A
    u_meromorphic := hua.meromorphicAt
    z_meromorphic := hza.meromorphicAt
    regular := hreg'
    moving := moving }
  exact ⟨g,rfl,rfl,hua,hza⟩

end HarperSquare.Preprint







