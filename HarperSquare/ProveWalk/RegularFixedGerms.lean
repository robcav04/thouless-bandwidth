import HarperSquare.ProveWalk.RegularLevelSolutions
import HarperSquare.ProveWalk.AnalyticGermEquation
import HarperSquare.ProveWalk.ConjugateMeromorphic
import HarperSquare.ProveWalk.RateODEUniqueness
import HarperSquare.PreprintCircuit

/-! Proposition 7.3 Step 1: real elapsed time preserves
the fixed locus. The supplied reflection covariance and local flow
uniqueness give the reflection identity for the actual moving germ. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma complex_reflected_curve_analytic (f : Flux) (γ : ℂ → TimePair)
    (ha : AnalyticAt ℂ γ 0) (hp : (γ 0).1 ≠ 0 ∧ (γ 0).2 ≠ 0) :
    AnalyticAt ℂ (fun t => Preprint.complexReflection f (γ (conj t))) 0 := by
  have hU : AnalyticAt ℂ (conjugateTime (fun t => (γ t).1)) 0 := by
    simpa only [Function.comp_def,map_zero] using! analytic_conjugate_time _ 0 (analyticAt_fst.comp ha)
  have hZ : AnalyticAt ℂ (conjugateTime (fun t => (γ t).2)) 0 := by
    simpa only [Function.comp_def,map_zero] using! analytic_conjugate_time _ 0 (analyticAt_snd.comp ha)
  have hu : conjugateTime (fun t => (γ t).1) 0 ≠ 0 := by
    intro he
    apply hp.1
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [conjugateTime,map_zero,Complex.conj_conj] using h
  have hz : conjugateTime (fun t => (γ t).2) 0 ≠ 0 := by
    intro he
    apply hp.2
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [conjugateTime,map_zero,Complex.conj_conj] using h
  by_cases hq : Odd f.q
  · simpa only [Preprint.complexReflection,if_pos hq,conjugateTime] using!
      (hU.inv hu).prod (analyticAt_const.mul hZ)
  · simpa only [Preprint.complexReflection,if_neg hq,conjugateTime] using!
      hU.neg.prod (hZ.inv hz)

lemma reflected_solution_germ (f : Flux) (γ : ℂ → TimePair)
    (ha : AnalyticAt ℂ γ 0) (hp : (γ 0).1 ≠ 0 ∧ (γ 0).2 ≠ 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt γ (Preprint.flowVelocity f (γ t)) t)
    (hfix : Preprint.complexReflection f (γ 0) = γ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), γ (conj t) = Preprint.complexReflection f (γ t) := by
  let J := Preprint.complexReflection f
  let η : ℂ → TimePair := fun t => J (γ (conj t))
  have hηa : AnalyticAt ℂ η 0 := complex_reflected_curve_analytic f γ ha hp
  have hunit : ∀ᶠ t in 𝓝 (0:ℂ), (γ t).1 ≠ 0 ∧ (γ t).2 ≠ 0 :=
    ((analyticAt_fst.comp ha).continuousAt.eventually_ne hp.1).and
      ((analyticAt_snd.comp ha).continuousAt.eventually_ne hp.2)
  have hreal : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hγR : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), HasDerivAt (fun v : ℝ => γ (v:ℂ))
      (Preprint.flowVelocity f (γ (r:ℂ))) r := by
    filter_upwards [hreal.eventually hd] with r hr
    exact pair_deriv_comp_ofReal γ _ r hr
  have hηR : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), HasDerivAt (fun v : ℝ => η (v:ℂ))
      (Preprint.flowVelocity f (η (r:ℂ))) r := by
    filter_upwards [hγR,hreal.eventually hunit] with r hr hru
    have hJ := Preprint.reflection_area_and_velocity f J (Or.inr rfl) (γ (r:ℂ)) hru
    have hderiv := hJ.1.hasFDerivAt.comp_hasDerivAt r hr
    rw [hJ.2.2] at hderiv
    have he : (fun v : ℝ => η (v:ℂ)) = (fun v : ℝ => J (γ (v:ℂ))) := by
      funext v
      simp only [η,Complex.conj_ofReal]
    rw [he]
    simpa only [Function.comp_def,η,Complex.conj_ofReal] using! hderiv
  have hγRc : ContinuousAt (fun r : ℝ => γ (r:ℂ)) 0 := by
    have h : ContinuousAt γ ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero] using ha.continuousAt
    exact h.comp Complex.continuous_ofReal.continuousAt
  have hηRc : ContinuousAt (fun r : ℝ => η (r:ℂ)) 0 := by
    have h : ContinuousAt η ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero] using hηa.continuousAt
    exact h.comp Complex.continuous_ofReal.continuousAt
  have hV : AnalyticAt ℂ (Preprint.flowVelocity f) (γ ((0:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_zero] using flowVelocity_analytic f (γ 0) hp
  have hinit : γ ((0:ℝ):ℂ) = η ((0:ℝ):ℂ) := by
    simpa only [Complex.ofReal_zero,η,map_zero] using hfix.symm
  have heR : (fun r : ℝ => γ (r:ℂ)) =ᶠ[𝓝 (0:ℝ)] (fun r : ℝ => η (r:ℂ)) := by
    apply analytic_rate_ode_unique (Preprint.flowVelocity f) (fun _ : ℝ => (1:ℂ)) _ _ 0 hV
      continuousAt_const hγRc hηRc
    · simpa only [one_smul] using hγR
    · simpa only [one_smul] using hηR
    · exact hinit
  have heC : γ =ᶠ[𝓝 (0:ℂ)] η := by
    apply (ha.frequently_eq_iff_eventually_eq hηa).mp
    simpa only [Complex.ofReal_zero] using (ofReal_tendsto_punctured 0).frequently
      ((heR.filter_mono nhdsWithin_le_nhds).frequently)
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [map_zero] using Complex.continuous_conj.tendsto (0:ℂ)
  filter_upwards [(hconj.eventually heC).filter_mono nhdsWithin_le_nhds] with t ht
  simpa only [η,J,Complex.conj_conj] using ht

lemma regular_fixed_level_germ (f : Flux) (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : D f p.1 p.2 = (4*x:ℂ))
    (hθ : Dtheta f p.1 p.2 ≠ 0) (hpi : p.1 ≠ -Complex.I)
    (hpdisk : ‖layerMultiplier p.1‖ < 1) (hfix : Preprint.complexReflection f p = p) :
    ∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ ∧ germ.u 0 = p.1 ∧ germ.z 0 = p.2 := by
  obtain ⟨germ,hu0,hz0,hua,hza⟩ := regular_level_germ f x p hp hlevel hθ
  let γ : ℂ → TimePair := fun t => (germ.u t,germ.z t)
  have hγa : AnalyticAt ℂ γ 0 := hua.prod hza
  have hγ0 : γ 0 = p := Prod.ext hu0 hz0
  have hγunit : (γ 0).1 ≠ 0 ∧ (γ 0).2 ≠ 0 := by rw [hγ0]; exact hp
  have hγd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt γ (Preprint.flowVelocity f (γ t)) t :=
    analytic_level_germ_equation germ hua hza (by rw [hu0]; exact hp.1) (by rw [hz0]; exact hp.2)
  have hγfix : Preprint.complexReflection f (γ 0) = γ 0 := by rw [hγ0]; exact hfix
  have hreflection := reflected_solution_germ f γ hγa hγunit hγd hγfix
  let w : ℂ → ℂ := fun t => layerMultiplier (germ.u t)
  have hden : germ.u 0+Complex.I ≠ 0 := by
    rw [hu0]
    intro he
    apply hpi
    linear_combination he
  have hwa : AnalyticAt ℂ w 0 := (hua.sub analyticAt_const).div (hua.add analyticAt_const) hden
  refine ⟨germ,⟨w,hwa,?_,Filter.Eventually.of_forall (fun _ => rfl),hreflection⟩,hu0,hz0⟩
  change ‖layerMultiplier (germ.u 0)‖ < 1
  rw [hu0]
  exact hpdisk

end HarperSquare.ProveWalk
