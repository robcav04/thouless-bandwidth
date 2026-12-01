import HarperSquare.PoissonSteps.HalfDifferential

/-! Example 7.4: ordinary second-order uniqueness in the cotangent and
reciprocal charts. The meromorphic function here is supplied by the actual
complete level orbit; no elliptic duplication or global elliptic witness is used. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps

theorem reciprocal_derivatives (c : ℂ → ℂ) (hc : MeromorphicOn c univ)
    (t : ℂ) (ha : AnalyticAt ℂ c t) (hn : c t ≠ 0) :
    let H := ExampleProofs.normalizedInverse c
    AnalyticAt ℂ H t ∧ H t=(c t)⁻¹ ∧
      deriv H t= -deriv c t/(c t)^2 ∧
      deriv (deriv H) t = 2*(deriv c t)^2/(c t)^3-deriv (deriv c) t/(c t)^2 := by
  let H := ExampleProofs.normalizedInverse c
  have he : H =ᶠ[𝓝 t] (fun v => (c v)⁻¹) := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with v hv hnv
    exact ExampleProofs.normalizedInverse_regular_value c hc v hv hnv
  have hd : deriv H =ᶠ[𝓝 t] (fun v => -deriv c v/(c v)^2) := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn,
      eventually_eventually_nhds.mpr he] with v hv hnv hev
    have hev' : H =ᶠ[𝓝 v] (fun s => (c s)⁻¹) := hev
    rw [hev'.deriv_eq]
    exact (hv.differentiableAt.hasDerivAt.inv hnv).deriv
  refine ⟨ExampleProofs.normalizedInverse_regular_analytic c hc t ha hn,he.eq_of_nhds,
    hd.eq_of_nhds,?_⟩
  rw [hd.deriv_eq]
  have h := (ha.deriv.differentiableAt.hasDerivAt.neg).div
    (ha.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 hn)
  change HasDerivAt (fun v : ℂ => -deriv c v/(c v)^2) _ t at h
  rw [h.deriv]
  simp only [Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hn]
  ring

theorem reciprocal_scalar_equation (x : ℝ) (c : ℂ → ℂ)
    (hc : MeromorphicOn c univ) (ha0 : AnalyticAt ℂ c 0)
    (hc0 : c 0 = Complex.I) (hd0 : deriv c 0=0)
    (henergy : ∀ t, AnalyticAt ℂ c t → deriv c t^2=(1+c t^2)*(1+c t^2-(x:ℂ)^2))
    (hODE : ∀ t, AnalyticAt ℂ c t → deriv (deriv c) t=2*c t^3+((2-x^2:ℝ):ℂ)*c t) :
    let H := ExampleProofs.normalizedInverse c
    (AnalyticAt ℂ H 0 ∧ H 0= -Complex.I ∧ deriv H 0=0) ∧
    ∀ t, AnalyticAt ℂ H t → deriv (deriv H) t=
      ((2-x^2:ℝ):ℂ)*H t+2*((1-x^2:ℝ):ℂ)*H t^3 := by
  let H := ExampleProofs.normalizedInverse c
  have hn0 : c 0 ≠ 0 := by rw [hc0]; exact Complex.I_ne_zero
  have hinit := reciprocal_derivatives c hc 0 ha0 hn0
  have hHm := ExampleProofs.normalizedInverse_meromorphic c
  have hright : MeromorphicOn (fun t => ((2-x^2:ℝ):ℂ)*H t+2*((1-x^2:ℝ):ℂ)*H t^3) univ := by
    intro t ht; have h := hHm t ht; fun_prop
  have he : deriv (deriv H) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => ((2-x^2:ℝ):ℂ)*H t+2*((1-x^2:ℝ):ℂ)*H t^3) := by
    filter_upwards [(ha0.eventually_analyticAt.and (ha0.continuousAt.eventually_ne hn0)).filter_mono nhdsWithin_le_nhds]
      with t ht
    have hh := reciprocal_derivatives c hc t ht.1 ht.2
    have hval : H t=(c t)⁻¹ := hh.2.1
    rw [hh.2.2.2,henergy t ht.1,hODE t ht.1,hval]
    push_cast
    field_simp [ht.2]
    ring
  refine ⟨⟨hinit.1,?_,?_⟩,?_⟩
  · simpa only [hc0,Complex.inv_I] using hinit.2.1
  · simpa only [hd0,neg_zero,zero_div] using hinit.2.2.1
  · intro t ht
    exact ExampleProofs.regular_identity _ _ t
      (ProveWalk.meromorphic_germ_global _ _ hHm.deriv.deriv hright he t)
      ht.deriv.deriv ((analyticAt_const.mul ht).add (analyticAt_const.mul (ht.pow 3)))

/-- The two second-order solutions with initial data (i,0) agree along
the entire real line, exactly as in Example 7.4. -/
theorem reflection_scalar_line (x : ℝ) (hx : x ∈ band) (c : ℂ → ℂ)
    (hn : ∀ t, AnalyticAt ℂ c t ∨ Tendsto (fun v => ‖c v‖) (𝓝[≠] t) atTop)
    (hODE : ∀ t, AnalyticAt ℂ c t → deriv (deriv c) t=2*c t^3+((2-x^2:ℝ):ℂ)*c t)
    (ha0 : AnalyticAt ℂ c 0) (hc0 : c 0=Complex.I) (hd0 : deriv c 0=0) :
    ∀ v : ℝ, AnalyticAt ℂ c v ∧ c v=Complex.I*(delta x (oneSiteAngle x v):ℂ) := by
  let P : ℂ → ℂ := fun a => 2*a^3+((2-x^2:ℝ):ℂ)*a
  let g : ℝ → ℂ × ℂ := fun v =>
    (Complex.I*(delta x (oneSiteAngle x v):ℂ),
      -Complex.I*(x^2*Real.sin (oneSiteAngle x v)*Real.cos (oneSiteAngle x v):ℝ))
  have hg : ∀ v, HasDerivAt g ((g v).2,(1:ℂ)^2*P (g v).1) v := by
    intro v
    simpa only [one_pow,one_mul] using (prop5d_shift_model x hx).2 v
  have hinit : (c 0,(1:ℂ)*deriv c 0)=g 0 := by
    rw [hc0,hd0,mul_zero]
    exact (prop5d_shift_model x hx).1.symm
  intro v
  have h := ExampleProofs.analytic_ode_propagation c P (by dsimp [P]; fun_prop)
    hn hODE 0 1 one_ne_zero g hg ha0 hinit v
  exact ⟨by simpa using h.1,by simpa using congrArg Prod.fst h.2⟩

/-- The printed imaginary descent, in the reciprocal chart. The origin
of elapsed time is temporarily placed at its turning point. -/
theorem vertical_reciprocal_line (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (H : ℂ → ℂ)
    (hn : ∀ t, AnalyticAt ℂ H t ∨ Tendsto (fun v => ‖H v‖) (𝓝[≠] t) atTop)
    (hODE : ∀ t, AnalyticAt ℂ H t → deriv (deriv H) t=
      ((2-x^2:ℝ):ℂ)*H t+2*((1-x^2:ℝ):ℂ)*H t^3)
    (ha0 : AnalyticAt ℂ H 0) (hH0 : H 0= -Complex.I) (hd0 : deriv H 0=0) :
    ∀ d : ℝ, AnalyticAt ℂ H (Complex.I*Kperp x-Complex.I*d) ∧
      H (Complex.I*Kperp x-Complex.I*d)=
        -Complex.I*(Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) d):ℂ) := by
  let m := Real.sqrt (1-x^2)
  have hm : |m|<1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    nlinarith [sq_pos_of_ne_zero (abs_pos.mp hx.1)]
  have hquarter : oneSiteAngle m (Kperp x)=Real.pi/2 := (prop5d_complementary_quarter m hm).2
  let P : ℂ → ℂ := fun a => ((2-x^2:ℝ):ℂ)*a+2*((1-x^2:ℝ):ℂ)*a^3
  let g : ℝ → ℂ × ℂ := fun d =>
    (-Complex.I*(Real.sin (oneSiteAngle m d):ℂ),
      -Complex.I*(Real.cos (oneSiteAngle m d)*delta m (oneSiteAngle m d):ℝ))
  have hg : ∀ d, HasDerivAt g ((g d).2,(-Complex.I)^2*P (g d).1) d :=
    (prop5d_complementary_sine_model x hx).2
  have hi : (H (Complex.I*Kperp x+(-Complex.I)*(Kperp x)),
      (-Complex.I)*deriv H (Complex.I*Kperp x+(-Complex.I)*(Kperp x)))=g (Kperp x) := by
    simp [g,show Complex.I*(Kperp x:ℂ)+(-Complex.I)*(Kperp x:ℂ)=0 by ring,
      hH0,hd0,hquarter]
  intro d
  have h := ExampleProofs.analytic_ode_propagation_on H P (by dsimp [P]; fun_prop)
    hn hODE (Complex.I*Kperp x) (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    g univ isOpen_univ isPreconnected_univ (fun v _ => hg v) (Kperp x) (mem_univ _)
    (by convert! ha0 using 1 <;> congr 1 <;> ring) hi d (mem_univ _)
  exact ⟨by convert! h.1 using 1 <;> congr 1 <;> ring,
    by convert! congrArg Prod.fst h.2 using 1 <;> congr 1 <;> ring⟩

end HarperSquare.PoissonSteps
