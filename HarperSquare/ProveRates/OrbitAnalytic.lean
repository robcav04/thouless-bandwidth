import HarperSquare.ProveRates.OrbitRegularity
import HarperSquare.ProveRates.AnalyticImplicit
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set

/-! Proposition 8.1 Step 3: analytic time charts, real reflection germs,
and the regular Hamiltonian vector field used to identify the circle. -/
noncomputable section
open scoped Topology ComplexConjugate
open Set Metric Filter MeasureTheory
namespace HarperSquare.Preprint

lemma positive_elapsed_clock (h : ℝ → ℝ) (base m : ℝ) (hm : 0 < m)
    (hc : Continuous h) (hb : ∀ a, m ≤ h a) :
    ∃ τ : ℝ ≃o ℝ, τ base = 0 ∧ ∀ a, HasDerivAt τ (h a) a := by
  -- Proposition 8.1 Step 3: positive time density, uniformly bounded
  -- below near the centre, gives a global increasing elapsed-time coordinate.
  let τ : ℝ → ℝ := fun a => ∫ t in base..a, h t
  have hd (a : ℝ) : HasDerivAt τ (h a) a :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable base a)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hmono : StrictMono τ := strictMono_of_deriv_pos (fun a => by
    rw [(hd a).deriv]
    exact hm.trans_le (hb a))
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr (fun a => (hd a).continuousAt)
  have hlo (a : ℝ) (ha : base ≤ a) : m*(a-base) ≤ τ a := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) ha (intervalIntegrable_const)
      (hc.intervalIntegrable base a) (fun t _ => hb t)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hh
  have hhi (a : ℝ) (ha : a ≤ base) : τ a ≤ m*(a-base) := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) ha (intervalIntegrable_const)
      (hc.intervalIntegrable a base) (fun t _ => hb t)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
    dsimp only [τ]
    rw [intervalIntegral.integral_symm]
    nlinarith
  have htop : Tendsto τ atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (max base (base+b/m))] with a ha
    have hab : base ≤ a := (le_max_left _ _).trans ha
    have hab' : base+b/m ≤ a := (le_max_right _ _).trans ha
    have hh := (div_le_iff₀ hm).mp (show b/m ≤ a-base by linarith)
    exact (by nlinarith : b ≤ m*(a-base)).trans (hlo a hab)
  have hbot : Tendsto τ atBot atBot := by
    apply Filter.tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_le_atBot (min base (base+b/m))] with a ha
    have hab : a ≤ base := ha.trans (min_le_left _ _)
    have hab' : a ≤ base+b/m := ha.trans (min_le_right _ _)
    have hh := (le_div_iff₀ hm).mp (show a-base ≤ b/m by linarith)
    exact (hhi a hab).trans (by nlinarith)
  have hsurj : Function.Surjective τ := hτc.surjective htop hbot
  let e := StrictMono.orderIsoOfSurjective τ hmono hsurj
  refine ⟨e,?_,?_⟩
  · change τ base = 0
    simp [τ]
  · intro a
    change HasDerivAt τ (h a) a
    exact hd a

lemma elapsed_clock_quasiperiodic (h τ : ℝ → ℝ) (L : ℝ)
    (hc : Continuous h) (hp : Function.Periodic h L)
    (hd : ∀ a, HasDerivAt τ (h a) a) :
    ∀ a, τ (a+L) = τ a+∫ t in (0:ℝ)..L, h t := by
  intro a
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a (a+L))
  rw [hp.intervalIntegral_add_eq a 0] at hh
  simp only [zero_add] at hh
  linarith



lemma mixed_angle_extension (F : ℂ × ℝ → ℂ) (x : ℂ) (a : ℝ)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
      F =ᶠ[𝓝 (x,a)] (fun q => G (q.1,(q.2:ℂ)))) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (a:ℂ) ∧ K a = F (x,a) ∧
      (fun b : ℝ => K b) =ᶠ[𝓝 a] (fun b => F (x,b)) := by
  obtain ⟨G,hG,he⟩ := hloc
  let K : ℂ → ℂ := fun z => G (x,z)
  have hK : AnalyticAt ℂ K (a:ℂ) :=
    hG.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine ⟨K,hK,he.self_of_nhds.symm,?_⟩
  have hm : Tendsto (fun b : ℝ => (x,b)) (𝓝 a) (𝓝 (x,a)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  filter_upwards [hm.eventually he] with b hb
  exact hb.symm

lemma mixed_comp_C_extension (F : ℂ × ℂ → ℂ) (C : ℂ → ℝ → ℂ) (p : ℂ × ℝ)
    (hF : AnalyticAt ℂ F (C p.1 p.2,(p.2:ℂ)))
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) :
    ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (p.1,(p.2:ℂ)) ∧
      (fun q : ℂ × ℝ => F (C q.1 q.2,(q.2:ℂ))) =ᶠ[𝓝 p]
        (fun q => H (q.1,(q.2:ℂ))) := by
  obtain ⟨G,hG,he⟩ := hloc
  let H : ℂ × ℂ → ℂ := fun q => F (G q,q.2)
  have hGval : G (p.1,(p.2:ℂ)) = C p.1 p.2 := he.self_of_nhds.symm
  have hH : AnalyticAt ℂ H (p.1,(p.2:ℂ)) :=
    hF.comp_of_eq (hG.prod analyticAt_snd) (by rw [hGval])
  refine ⟨H,hH,?_⟩
  filter_upwards [he] with q hq
  change F (C q.1 q.2,(q.2:ℂ)) = F (G (q.1,(q.2:ℂ)),(q.2:ℂ))
  rw [hq]

lemma coordinate_velocity_from_area (q κ δ u z Cx Du Dz Ua : ℂ)
    (hq : q ≠ 0) (hκ : κ ≠ 0) (hδ : δ ≠ 0) (hDu : Du ≠ 0)
    (hx : (u*(-2*Complex.I*κ/(q*δ)))*Cx*Du = 4)
    (ha : Ua*Du+(z/(2*κ))*Dz = 0) :
    (Cx/δ)*(Complex.I/(4*q)*u*z*Dz) = Ua ∧
      (Cx/δ)*(-Complex.I/(4*q)*u*z*Du) = z/(2*κ) := by
  -- Proposition 8.1 Step 2's area equation: the two level derivatives
  -- determine the Hamiltonian velocity after multiplication by C_x/Delta.
  have hz : (Cx/δ)*(-Complex.I/(4*q)*u*z*Du) = z/(2*κ) := by
    calc
      _ = ((u*(-2*Complex.I*κ/(q*δ)))*Cx*Du)*(z/(8*κ)) := by
        field_simp [hq,hκ,hδ] <;> ring
      _ = 4*(z/(8*κ)) := by rw [hx]
      _ = _ := by field_simp [hκ] <;> ring
  refine ⟨?_,hz⟩
  apply mul_right_cancel₀ hDu
  calc
    ((Cx/δ)*(Complex.I/(4*q)*u*z*Dz))*Du =
        -((Cx/δ)*(-Complex.I/(4*q)*u*z*Du))*Dz := by ring
    _ = -(z/(2*κ))*Dz := by rw [hz]
    _ = Ua*Du := by linear_combination -ha



lemma analytic_elapsed_inverse (H : ℂ → ℂ) (a : ℂ) (hH : AnalyticAt ℂ H a) (hHa : H a ≠ 0) :
    ∃ S A : ℂ → ℂ, AnalyticAt ℂ S a ∧ S a = 0 ∧ HasDerivAt S (H a) a ∧
      AnalyticAt ℂ A 0 ∧ A 0 = a ∧
      (∀ᶠ s in 𝓝 a, HasDerivAt S (H s) s) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), S (A t) = t) ∧
      (∀ᶠ s in 𝓝 a, A (S s) = s) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt A (H (A t))⁻¹ t) := by
  -- Proposition 8.1 Step 3: locally integrate d tau=H d alpha and
  -- invert the nonvanishing elapsed-time differential holomorphically.
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hH.eventually_analyticAt
  have hDiff : DifferentiableOn ℂ H (ball a r) := fun z hz =>
    (hball (by simpa only [mem_ball] using hz)).differentiableAt.differentiableWithinAt
  obtain ⟨P,hP⟩ := hDiff.isExactOn_ball
  have hPa : AnalyticAt ℂ P a :=
    (show DifferentiableOn ℂ P (ball a r) from fun z hz => (hP z hz).differentiableAt.differentiableWithinAt).analyticOnNhd
      isOpen_ball a (mem_ball_self hr)
  let S : ℂ → ℂ := fun z => P z-P a
  have hSa : AnalyticAt ℂ S a := hPa.sub analyticAt_const
  have hS0 : S a = 0 := by simp [S]
  have hSD : HasDerivAt S (H a) a := (hP a (mem_ball_self hr)).sub_const _
  have hSDe : ∀ᶠ s in 𝓝 a, HasDerivAt S (H s) s := by
    filter_upwards [ball_mem_nhds a hr] with s hs
    exact (hP s hs).sub_const _
  let F : ℂ × ℂ → ℂ := fun p => S p.2-p.1
  have hS2 : AnalyticAt ℂ (fun p : ℂ × ℂ => S p.2) (0,a) :=
    hSa.comp_of_eq (f := fun p : ℂ × ℂ => p.2) analyticAt_snd rfl
  have hX : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0,a) := analyticAt_fst
  have hF : AnalyticAt ℂ F (0,a) := by
    simpa only [F,Pi.sub_apply] using! hS2.sub hX
  have hFD : HasDerivAt (fun z => F (0,z)) (H a) a := by
    simpa only [F,sub_zero] using hSD
  obtain ⟨A,hA0,hAa,hAe,hAu⟩ := complex_analytic_simple_root F 0 a (H a) hF
    (by simp [F,hS0]) hFD hHa
  have hRight : ∀ᶠ t in 𝓝 (0:ℂ), S (A t) = t := by
    filter_upwards [hAe] with t ht
    exact sub_eq_zero.mp ht
  have hLeft : ∀ᶠ s in 𝓝 a, A (S s) = s := by
    have hm : Tendsto (fun s : ℂ => (S s,s)) (𝓝 a) (𝓝 (0,a)) := by
      simpa only [hS0,id_eq] using! (hSa.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [hm.eventually hAu] with s hs
    exact hs.mp (by simp [F])
  have hAD : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt A (H (A t))⁻¹ t := by
    have hm : Tendsto A (𝓝 (0:ℂ)) (𝓝 a) := by simpa only [hA0] using hAa.continuousAt.tendsto
    filter_upwards [hAa.eventually_analyticAt,hm.eventually hSDe,hRight.eventually_nhds] with t hAt hSt hEt
    have hEt' : (fun z => S (A z)) =ᶠ[𝓝 t] (fun z => z) := hEt
    have hh := hSt.comp t hAt.differentiableAt.hasDerivAt
    have hprod : H (A t)*deriv A t = 1 :=
      (hh.congr_of_eventuallyEq hEt'.symm).unique (hasDerivAt_id t)
    have hn : H (A t) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    have he : deriv A t = (H (A t))⁻¹ := by
      apply mul_left_cancel₀ hn
      rw [hprod,mul_inv_cancel₀ hn]
    simpa only [he] using hAt.differentiableAt.hasDerivAt
  exact ⟨S,A,hSa,hS0,hSD,hAa,hA0,hSDe,hRight,hLeft,hAD⟩



lemma meromorphic_real_germ (F G : ℂ → ℂ) (a : ℝ)
    (hF : MeromorphicAt F (a:ℂ)) (hG : MeromorphicAt G (a:ℂ))
    (he : (fun t : ℝ => F t) =ᶠ[𝓝[≠] a] (fun t => G t)) :
    F =ᶠ[𝓝[≠] (a:ℂ)] G := by
  -- Proposition 8.1 Step 3: equality along a real elapsed-time interval
  -- identifies the complex analytic/meromorphic solution germs.
  apply (hF.frequently_eq_iff_eventuallyEq hG).mp
  by_contra hh
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] (a:ℂ), F z ≠ G z := not_frequently.mp hh
  obtain ⟨t,ht,hn⟩ := (he.and ((real_cast_tendsto_punctured a).eventually hn)).exists
  exact hn ht

lemma analytic_real_germ (F G : ℂ → ℂ) (a : ℝ)
    (hF : AnalyticAt ℂ F (a:ℂ)) (hG : AnalyticAt ℂ G (a:ℂ))
    (he : (fun t : ℝ => F t) =ᶠ[𝓝[≠] a] (fun t => G t)) :
    F =ᶠ[𝓝 (a:ℂ)] G := by
  exact (hF.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hG.meromorphicNFAt).mp
    (meromorphic_real_germ F G a hF.meromorphicAt hG.meromorphicAt he)

lemma analytic_conjugate_real (F : ℂ → ℂ) (a : ℝ) (hF : AnalyticAt ℂ F (a:ℂ)) :
    AnalyticAt ℂ (fun z => conj (F (conj z))) (a:ℂ) := by
  have hm : Tendsto conj (𝓝 (a:ℂ)) (𝓝 (a:ℂ)) := by
    have hc : ContinuousAt conj (a:ℂ) := Complex.continuous_conj.continuousAt
    simpa only [Complex.conj_ofReal] using hc.tendsto
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hm.eventually hF.eventually_analyticAt)
  have hd : DifferentiableOn ℂ (fun z => conj (F (conj z))) (ball (a:ℂ) r) := by
    intro z hz
    have hh := (hball (by simpa only [mem_ball] using hz)).differentiableAt.conj_conj
    have hh' : DifferentiableAt ℂ (fun z => conj (F (conj z))) z := by
      simpa only [Function.comp_apply,Complex.conj_conj] using! hh
    exact hh'.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball (a:ℂ) (mem_ball_self hr)

lemma reflection_fixed_complex_germ (f : Flux) (u z : ℂ → ℂ)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hr : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (u t,z t) = complexReflection f (u t,z t)) :
    ∀ᶠ t : ℂ in 𝓝 (0:ℂ), (u (conj t),z (conj t)) = complexReflection f (u t,z t) := by
  -- The real graph lies on the reflection-fixed locus. Holomorphic
  -- uniqueness extends this to the conjugated complex-time germ.
  let U : ℂ → ℂ := fun t => (complexReflection f (u (conj t),z (conj t))).1
  let Z : ℂ → ℂ := fun t => (complexReflection f (u (conj t),z (conj t))).2
  have huc := analytic_conjugate_real u 0 hu
  have hzc := analytic_conjugate_real z 0 hz
  have hucn : conj (u 0) ≠ 0 := by
    intro he
    apply hu0
    simpa only [Complex.conj_conj,map_zero] using congrArg conj he
  have hzcn : conj (z 0) ≠ 0 := by
    intro he
    apply hz0
    simpa only [Complex.conj_conj,map_zero] using congrArg conj he
  have hU : AnalyticAt ℂ U 0 := by
    by_cases ho : Odd f.q
    · simp only [U,complexReflection,if_pos ho]
      exact huc.inv (by simpa only [Complex.ofReal_zero,map_zero] using hucn)
    · simp only [U,complexReflection,if_neg ho]
      exact huc.neg
  have hZ : AnalyticAt ℂ Z 0 := by
    by_cases ho : Odd f.q
    · simp only [Z,complexReflection,if_pos ho]
      exact analyticAt_const.mul hzc
    · simp only [Z,complexReflection,if_neg ho]
      exact hzc.inv (by simpa only [Complex.ofReal_zero,map_zero] using hzcn)
  have hUr : (fun t : ℝ => u t) =ᶠ[𝓝[≠] (0:ℝ)] (fun t => U t) := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [U,Complex.conj_ofReal] using congrArg Prod.fst ht
  have hZr : (fun t : ℝ => z t) =ᶠ[𝓝[≠] (0:ℝ)] (fun t => Z t) := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [Z,Complex.conj_ofReal] using congrArg Prod.snd ht
  have hUe := analytic_real_germ u U 0 hu hU hUr
  have hZe := analytic_real_germ z Z 0 hz hZ hZr
  have hm : Tendsto conj (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have hc : ContinuousAt conj (0:ℂ) := Complex.continuous_conj.continuousAt
    simpa only [map_zero] using hc.tendsto
  filter_upwards [hm.eventually hUe,hm.eventually hZe] with t ht hs
  apply Prod.ext
  · simpa only [U,Complex.conj_conj] using ht
  · simpa only [Z,Complex.conj_conj] using hs



set_option backward.isDefEq.respectTransparency false in
lemma D_pair_analytic (f : Flux) (p : ℂ × ℂ) (hu : p.1 ≠ 0) (hz : p.2 ≠ 0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => D f q.1 q.2) p := by
  -- The regular torus chart of Proposition 8.1 Step 3 is holomorphic:
  -- every cleared row is rational in the two nonzero input coordinates.
  have hf : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p := analyticAt_snd
  have hrow (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun q : ℂ × ℂ => Frow f q.1 q.2 (-1) n i j) p := by
    fin_cases i <;> fin_cases j <;> dsimp only [Frow,rowOver]
    · exact (hf.add (hf.inv hu)).div hg hz
    · exact hf.sub (analyticAt_const.div hf hu)
    · exact hf.sub (analyticAt_const.div hf hu)
    · exact (hf.add (hf.inv hu)).mul hg
  have hprod (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun q : ℂ × ℂ => ordered (Frow f q.1 q.2 (-1)) n i j) p :=
    ordered_parameter_analytic _ p hrow n i j
  unfold D transfer Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  exact (hprod f.q 0 0).add (hprod f.q 1 1)

lemma partial_deriv_pair (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (hF : DifferentiableAt ℂ F p) :
    deriv (fun u : ℂ => F (u,p.2)) p.1 = fderiv ℂ F p (1,0) ∧
      deriv (fun z : ℂ => F (p.1,z)) p.2 = fderiv ℂ F p (0,1) := by
  constructor
  · simpa only [Function.comp_def,id_eq] using!
      (hF.hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  · simpa only [Function.comp_def,id_eq] using!
      (hF.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

lemma flowVelocity_analytic (f : Flux) (p : ℂ × ℂ) (hu : p.1 ≠ 0) (hz : p.2 ≠ 0) :
    AnalyticAt ℂ (flowVelocity f) p := by
  -- Proposition 8.1 Step 3: the elapsed-time vector field is analytic
  -- on the same regular chart, so the real curve identifies a complex germ.
  let F : ℂ × ℂ → ℂ := fun q => D f q.1 q.2
  have hF : AnalyticAt ℂ F p := D_pair_analytic f p hu hz
  have hdU : AnalyticAt ℂ (fun q => fderiv ℂ F q ((1,0):ℂ × ℂ)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)).analyticAt _).comp hF.fderiv
  have hdZ : AnalyticAt ℂ (fun q => fderiv ℂ F q ((0,1):ℂ × ℂ)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)).analyticAt _).comp hF.fderiv
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ => (Complex.I/(4*f.q))*q.1*q.2) p :=
    (analyticAt_const.mul analyticAt_fst).mul analyticAt_snd
  let V : ℂ × ℂ → ℂ × ℂ := fun q =>
    ((Complex.I/(4*f.q))*q.1*q.2*fderiv ℂ F q (0,1),
     -((Complex.I/(4*f.q))*q.1*q.2)*fderiv ℂ F q (1,0))
  have hV : AnalyticAt ℂ V p := (hlin.mul hdZ).prod (hlin.neg.mul hdU)
  have he : V =ᶠ[𝓝 p] flowVelocity f := by
    filter_upwards [continuousAt_fst.eventually_ne hu,continuousAt_snd.eventually_ne hz] with q hqu hqz
    obtain ⟨hU,hZ⟩ := partial_deriv_pair F q (D_pair_analytic f q hqu hqz).differentiableAt
    dsimp only [F] at hU hZ
    dsimp only [V,flowVelocity]
    rw [hU,hZ]
    apply Prod.ext <;> ring
  exact hV.congr he


end HarperSquare.Preprint

