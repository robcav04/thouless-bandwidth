import HarperSquare.ProveFlow.OneSiteAlgebra
import HarperSquare.ProveFlow.MeromorphicOrbit

/-! Lemma 6.4(ii): the given one-site orbit on its physical real oval.
The multiplier chart resolves the two momentum stops in the printed quartic
calculation; the elapsed-time clock is the one from Example 3.3. -/
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace HarperSquare.ProveFlow

structure OneSiteTorusData (x : ℝ) (u z w : ℂ → ℂ) : Prop where
  dense : ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
    u t ≠ 0 ∧ z t ≠ 0 ∧ u t ≠ -Complex.I ∧ AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t
  equation : ∀ t, u t ≠ 0 → z t ≠ 0 → AnalyticAt ℂ u t → AnalyticAt ℂ z t →
    r (u t)*(z t+(z t)⁻¹) = (4*x:ℂ) ∧
    HasDerivAt u (Complex.I/4*((u t)^2+1)*(z t-(z t)⁻¹)) t ∧
    HasDerivAt z (-Complex.I/4*(u t-(u t)⁻¹)*((z t)^2+1)) t
  multiplier : ∀ t, AnalyticAt ℂ u t → u t ≠ -Complex.I → w t = layerMultiplier (u t)

theorem one_site_ordinary_wz (x : ℝ) (hx : x ≠ 0) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (s : ℂ)
    (hu : u s ≠ 0) (hz : z s ≠ 0) (hup : u s ≠ -Complex.I)
    (hau : AnalyticAt ℂ u s) (haz : AnalyticAt ℂ z s) :
    HasDerivAt w (oneSiteWZVelocity x (w s,z s)).1 s ∧
    HasDerivAt z (oneSiteWZVelocity x (w s,z s)).2 s ∧
    (z s)^2+1+Complex.I*(x:ℂ)*z s*((w s)⁻¹-w s) = 0 := by
  obtain ⟨hlevel,hdu,hdz⟩ := h.equation s hu hz hau haz
  have hum : u s ≠ Complex.I := by
    intro he
    have hr : r Complex.I = 0 := by norm_num [r,Complex.inv_I]
    have hx' : (4*x:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hx)
    apply hx'
    rw [← hlevel,he,hr,zero_mul]
  have hwval := h.multiplier s hau hup
  have hm : w =ᶠ[𝓝 s] (fun t => layerMultiplier (u t)) := by
    filter_upwards [hau.eventually_analyticAt,hau.continuousAt.eventually_ne hup] with t ht hnt
    exact h.multiplier t ht hnt
  have hchain := (multiplier_hasDerivAt (u s) hup).comp (h := u) s hdu
  obtain ⟨hquad,hwvel,hzvel⟩ := one_site_wz_algebra x (u s) (z s) hu hz hup hum hlevel
  refine ⟨?_,?_,?_⟩
  · convert hchain.congr_of_eventuallyEq hm using 1
    rw [hwval]
    exact hwvel.symm
  · convert hdz using 1
    rw [hwval]
    exact hzvel.symm
  · rw [hwval]
    exact hquad

theorem continuous_punctured_eq (f g : ℂ → ℂ) (s : ℂ)
    (hf : ContinuousAt f s) (hg : ContinuousAt g s)
    (he : f =ᶠ[𝓝[≠] s] g) : f s = g s := by
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

theorem one_site_wz_at_regular (x : ℝ) (hx : x ≠ 0) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (s : ℂ)
    (hw : AnalyticAt ℂ w s) (hz : AnalyticAt ℂ z s) (hwn : w s ≠ 0) (hzn : z s ≠ 0) :
    HasDerivAt w (oneSiteWZVelocity x (w s,z s)).1 s ∧
    HasDerivAt z (oneSiteWZVelocity x (w s,z s)).2 s ∧
    (z s)^2+1+Complex.I*(x:ℂ)*z s*((w s)⁻¹-w s) = 0 := by
  have hev : ∀ᶠ t in 𝓝[≠] s,
      HasDerivAt w (oneSiteWZVelocity x (w t,z t)).1 t ∧
      HasDerivAt z (oneSiteWZVelocity x (w t,z t)).2 t ∧
      (z t)^2+1+Complex.I*(x:ℂ)*z t*((w t)⁻¹-w t) = 0 := by
    filter_upwards [h.dense s] with t ht
    exact one_site_ordinary_wz x hx u z w h t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  have hwc := hw.continuousAt
  have hzc := hz.continuousAt
  have hVw : ContinuousAt (fun t => (oneSiteWZVelocity x (w t,z t)).1) s := by
    dsimp [oneSiteWZVelocity]
    fun_prop (disch := assumption)
  have hVz : ContinuousAt (fun t => (oneSiteWZVelocity x (w t,z t)).2) s := by
    dsimp [oneSiteWZVelocity]
    fun_prop (disch := assumption)
  have hwder := continuous_punctured_eq (deriv w)
    (fun t => (oneSiteWZVelocity x (w t,z t)).1) s hw.deriv.continuousAt hVw
    (hev.mono fun _ ht => ht.1.deriv)
  have hzder := continuous_punctured_eq (deriv z)
    (fun t => (oneSiteWZVelocity x (w t,z t)).2) s hz.deriv.continuousAt hVz
    (hev.mono fun _ ht => ht.2.1.deriv)
  refine ⟨by rw [← hwder]; exact hw.differentiableAt.hasDerivAt,
    by rw [← hzder]; exact hz.differentiableAt.hasDerivAt,?_⟩
  apply continuous_punctured_eq _ (fun _ => 0) s _ continuousAt_const
    (hev.mono fun _ ht => ht.2.2)
  fun_prop (disch := assumption)

theorem one_site_quad_eventually (x : ℝ) (hx : x ≠ 0) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, (z t)^2+1+Complex.I*(x:ℂ)*z t*((w t)⁻¹-w t) = 0 := by
  filter_upwards [h.dense s] with t ht
  exact (one_site_ordinary_wz x hx u z w h t
    ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2).2.2

/-- The one-site quadratic has monic leading and nonzero constant terms;
over a regular nonzero multiplier it excludes both a pole and a zero of z. -/
theorem one_site_initial_z (x : ℝ) (hx : x ≠ 0) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (hznf : MeromorphicNFOn z univ)
    (hw : AnalyticAt ℂ w 0) (hwn : w 0 ≠ 0) : AnalyticAt ℂ z 0 ∧ z 0 ≠ 0 := by
  have hquad := one_site_quad_eventually x hx u z w h 0
  have hwlim : Tendsto w (𝓝[≠] (0:ℂ)) (𝓝 (w 0)) :=
    hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hwinv := hwlim.inv₀ hwn
  have hza : AnalyticAt ℂ z 0 := by
    rcases nf_regular_or_pole z hznf 0 with hza | hpole
    · exact hza
    · exfalso
      have hzinv : Tendsto (fun t => (z t)⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) :=
        Filter.tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hpole)
      have hlim : Tendsto
          (fun t => 1+((z t)⁻¹)^2+Complex.I*(x:ℂ)*(z t)⁻¹*((w t)⁻¹-w t))
          (𝓝[≠] (0:ℂ)) (𝓝 (1:ℂ)) := by
        convert (tendsto_const_nhds.add (hzinv.pow 2)).add
          ((hzinv.const_mul (Complex.I*(x:ℂ))).mul (hwinv.sub hwlim)) using 1 <;> simp
      have hscaled : (fun t => 1+((z t)⁻¹)^2+Complex.I*(x:ℂ)*(z t)⁻¹*((w t)⁻¹-w t))
          =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
        filter_upwards [hquad,h.dense 0,
          (hw.continuousAt.eventually_ne hwn).filter_mono nhdsWithin_le_nhds] with t hqt ht hwt
        have hzt := ht.2.1
        field_simp [hzt,hwt] at hqt ⊢
        linear_combination hqt
      exact one_ne_zero (tendsto_nhds_unique (hlim.congr' hscaled) tendsto_const_nhds)
  refine ⟨hza,?_⟩
  intro hz0
  have hwc := hw.continuousAt
  have hzc := hza.continuousAt
  have hq0 := continuous_punctured_eq
    (fun t => (z t)^2+1+Complex.I*(x:ℂ)*z t*((w t)⁻¹-w t)) (fun _ => 0) 0
    (by fun_prop (disch := assumption)) continuousAt_const hquad
  simpa [hz0] using hq0

theorem initial_physical_pair (x : ℝ) (hx : |x| < 1) (w z : ℂ) (hw : ‖w‖ = 1)
    (hq : z^2+1+Complex.I*(x:ℂ)*z*(w⁻¹-w) = 0) :
    ∃ k₀ : ℝ, ∃ c : Bool, w = physicalW x k₀ c 0 ∧ z = physicalZ x k₀ c 0 := by
  let k₀ : ℝ := -Complex.arg w
  have hp : phase (-k₀) = w := by
    simpa only [hw,Complex.ofReal_one,one_mul,phase,k₀,neg_neg] using
      Complex.norm_mul_exp_arg_mul_I w
  have hdiff : w⁻¹-w = 2*Complex.I*(Real.sin k₀:ℝ) := by
    have hwim : w.im = -Real.sin k₀ := by
      rw [← hp]
      change (Complex.exp (((-k₀:ℝ):ℂ)*Complex.I)).im = -Real.sin k₀
      rw [Complex.exp_mul_I]
      simp [Complex.sin_ofReal_re]
    rw [Complex.inv_eq_conj hw]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hwim,Complex.sin_ofReal_re] <;> ring
  have hcoef : Complex.I*(x:ℂ)*(w⁻¹-w) = -(2:ℂ)*(x*Real.sin k₀:ℝ) := by
    rw [hdiff]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hq' : z^2-2*(x*Real.sin k₀:ℝ)*z+1 = 0 := by
    have he : z^2+1+(Complex.I*(x:ℂ)*(w⁻¹-w))*z = 0 := by linear_combination hq
    rw [hcoef] at he
    linear_combination he
  have ha : |x*Real.sin k₀| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one k₀) (abs_nonneg x)).trans_lt
      (by simpa using hx)
  obtain ⟨hre,him⟩ := quadratic_real_root_coordinates (x*Real.sin k₀) ha z hq'
  have hsq : z.im^2 = delta x k₀^2 := by rw [delta_sq x hx]; nlinarith [him]
  obtain ⟨c,hc⟩ : ∃ c : Bool, z.im = orientation c*delta x k₀ := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with h | h
    · exact ⟨true,by simpa [orientation] using h⟩
    · exact ⟨false,by simpa [orientation] using h⟩
  refine ⟨k₀,c,?_,?_⟩
  · simpa only [physicalW,physicalAngle_zero x hx] using hp.symm
  · apply Complex.ext
    · simpa only [physicalZ,physicalAngle_zero x hx,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
        zero_mul,sub_zero,add_zero] using hre
    · simpa only [physicalZ,physicalAngle_zero x hx,Complex.add_im,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
        zero_mul,one_mul,zero_add,add_zero] using hc

/-- The two real ovals of Lemma 6.4(ii) are exactly the two signs of the
positive elapsed-time velocity in Example 3.3. -/
theorem one_site_real_model (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (hwNF : MeromorphicNFOn w univ)
    (hzNF : MeromorphicNFOn z univ) (hw0 : AnalyticAt ℂ w 0) (hphys : ‖w 0‖ = 1) :
    ∃ k₀ : ℝ, ∃ c : Bool, ∀ s : ℝ,
      AnalyticAt ℂ w s ∧ AnalyticAt ℂ z s ∧
      w s = physicalW x k₀ c s ∧ z s = physicalZ x k₀ c s := by
  have hx0 : x ≠ 0 := abs_pos.mp hx.1
  have hwn : w 0 ≠ 0 := by intro he; simp [he] at hphys
  obtain ⟨hz0,hzn⟩ := one_site_initial_z x hx0 u z w h hzNF hw0 hwn
  have hq0 := (one_site_wz_at_regular x hx0 u z w h 0 hw0 hz0 hwn hzn).2.2
  obtain ⟨k₀,c,hwval,hzval⟩ := initial_physical_pair x hx.2 (w 0) (z 0) hphys hq0
  let y : ℝ → ℂ × ℂ := fun s => (physicalW x k₀ c s,physicalZ x k₀ c s)
  have hy (s : ℝ) : HasDerivAt y (oneSiteWZVelocity x (y s)) s :=
    physical_model_deriv x hx.2 k₀ c s
  have hne (s : ℝ) : (y s).1 ≠ 0 ∧ (y s).2 ≠ 0 := by
    constructor
    · intro he
      have hh := physicalW_norm x k₀ c s
      change ‖(y s).1‖ = 1 at hh
      simp [he] at hh
    · intro he
      have hh := physicalZ_norm x hx.2 k₀ c s
      change ‖(y s).2‖ = 1 at hh
      simp [he] at hh
  have hV (s : ℝ) : AnalyticAt ℂ (oneSiteWZVelocity x) (y s) := by
    have hwne := (hne s).1
    have hzne := (hne s).2
    change AnalyticAt ℂ (fun p : ℂ × ℂ =>
      (-p.1/2*(p.2-p.2⁻¹),-Complex.I*(x:ℂ)/2*p.2*(p.1+p.1⁻¹))) (y s)
    have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (y s) := analyticAt_fst
    have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (y s) := analyticAt_snd
    have hfirst : AnalyticAt ℂ (fun p : ℂ × ℂ => -p.1/2*(p.2-p.2⁻¹)) (y s) :=
      hf.neg.div_const.mul (hg.sub (hg.inv hzne))
    have hsecond : AnalyticAt ℂ
        (fun p : ℂ × ℂ => (-Complex.I*(x:ℂ)/2)*p.2*(p.1+p.1⁻¹)) (y s) :=
      (analyticAt_const.mul hg).mul (hf.add (hf.inv hwne))
    exact hfirst.prod hsecond
  have hODE (s : ℂ) (hws : AnalyticAt ℂ w s) (hzs : AnalyticAt ℂ z s)
      (hwns : w s ≠ 0) (hzns : z s ≠ 0) :=
    (one_site_wz_at_regular x hx0 u z w h s hws hzs hwns hzns)
  have hall := meromorphic_pair_real_propagation w z hwNF hzNF (oneSiteWZVelocity x) y
    hy hV hne (fun s hws hzs hwns hzns =>
      ⟨(hODE s hws hzs hwns hzns).1,(hODE s hws hzs hwns hzns).2.1⟩)
    hw0 hz0 (Prod.ext hwval hzval)
  refine ⟨k₀,c,?_⟩
  intro s
  exact ⟨(hall s).1,(hall s).2.1,congrArg Prod.fst (hall s).2.2,
    congrArg Prod.snd (hall s).2.2⟩

theorem translation_punctured (T : ℂ) :
    Tendsto (fun t : ℂ => t+T) (𝓝[≠] (0:ℂ)) (𝓝[≠] T) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : Continuous (fun t : ℂ => t+T) := continuous_id.add continuous_const
    simpa using (hc.continuousAt.tendsto (x := (0:ℂ))).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mem_compl_iff,mem_singleton_iff,add_eq_right] using ht

theorem wz_return_of_uz_return (x : ℝ) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (T : ℂ)
    (he : (fun t => (u (t+T),z (t+T))) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (u t,z t))) :
    (fun t => w (t+T)) =ᶠ[𝓝[≠] (0:ℂ)] w := by
  filter_upwards [he,h.dense 0,(translation_punctured T).eventually (h.dense T)] with t het ht hTt
  rw [h.multiplier (t+T) hTt.2.2.2.1 hTt.2.2.1,
    h.multiplier t ht.2.2.2.1 ht.2.2.1]
  exact congrArg layerMultiplier (show u (t+T) = u t from congrArg Prod.fst het)

theorem uz_return_of_wz_return (x : ℝ) (u z w : ℂ → ℂ)
    (h : OneSiteTorusData x u z w) (T : ℂ)
    (hw : (fun t => w (t+T)) =ᶠ[𝓝[≠] (0:ℂ)] w)
    (hz : (fun t => z (t+T)) =ᶠ[𝓝[≠] (0:ℂ)] z) :
    (fun t => (u (t+T),z (t+T))) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (u t,z t)) := by
  filter_upwards [hw,hz,h.dense 0,(translation_punctured T).eventually (h.dense T)] with t hwt hzt ht hTt
  apply Prod.ext _ hzt
  apply multiplier_injective _ _ hTt.2.2.1 ht.2.2.1
  rw [← h.multiplier (t+T) hTt.2.2.2.1 hTt.2.2.1,
    ← h.multiplier t ht.2.2.2.1 ht.2.2.1]
  exact hwt

/-- Lemma 6.4(ii), all real returns on either physical oval. Equalities of
meromorphic germs include the two momentum stops. -/
theorem one_site_periods_from_torus_data (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (u z w : ℂ → ℂ) (h : OneSiteTorusData x u z w)
    (hwNF : MeromorphicNFOn w univ) (hzNF : MeromorphicNFOn z univ)
    (hw0 : AnalyticAt ℂ w 0) (hphys : ‖w 0‖ = 1) (T : ℝ) :
    ((fun t => (u (t+T),z (t+T))) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (u t,z t))) ↔
      ∃ n : ℤ, T = n*(4*K x) := by
  obtain ⟨k₀,c,hmodel⟩ := one_site_real_model x hx u z w h hwNF hzNF hw0 hphys
  constructor
  · intro he
    have hwg := wz_return_of_uz_return x u z w h T he
    have haw : AnalyticAt ℂ (fun t : ℂ => w (t+T)) 0 :=
      (hmodel T).1.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
    have hret := continuous_punctured_eq (fun t : ℂ => w (t+T)) w 0
      haw.continuousAt hw0.continuousAt hwg
    have hret' : w T = w 0 := by simpa using hret
    have hwzero : w (0:ℂ) = physicalW x k₀ c 0 := by simpa using (hmodel 0).2.2.1
    rw [(hmodel T).2.2.1,hwzero] at hret'
    exact (physicalW_returns x hx.2 k₀ c T).mp hret'
  · rintro ⟨n,rfl⟩
    let T : ℝ := n*(4*K x)
    have hwr (s : ℝ) : w ((s:ℂ)+T) = w s := by
      have he := physicalW_int_period x hx.2 k₀ c s n
      rw [← (hmodel (s+T)).2.2.1,← (hmodel s).2.2.1] at he
      simpa only [Complex.ofReal_add] using he
    have hzr (s : ℝ) : z ((s:ℂ)+T) = z s := by
      have he := physicalZ_int_period x hx.2 k₀ c s n
      rw [← (hmodel (s+T)).2.2.2,← (hmodel s).2.2.2] at he
      simpa only [Complex.ofReal_add] using he
    have haw : AnalyticAt ℂ (fun t : ℂ => w (t+T)) 0 :=
      (hmodel T).1.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
    have haz : AnalyticAt ℂ (fun t : ℂ => z (t+T)) 0 :=
      (hmodel T).2.1.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
    have hwe := analytic_real_germ_eq (fun t : ℂ => w (t+T)) w haw hw0 (Eventually.of_forall hwr)
    have hze := analytic_real_germ_eq (fun t : ℂ => z (t+T)) z haz
      (by simpa using (hmodel 0).2.1) (Eventually.of_forall hzr)
    exact uz_return_of_wz_return x u z w h T
      (hwe.filter_mono nhdsWithin_le_nhds) (hze.filter_mono nhdsWithin_le_nhds)

end HarperSquare.ProveFlow
