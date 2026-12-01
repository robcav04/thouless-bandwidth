import HarperSquare.StopProofs.AnalyticBranches

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.StopProofs

lemma R_eq_of_running (f : Flux) (t k : ℝ) (F : ℝ → ℝ)
    (hc : ContinuousAt F k)
    (he : ∀ᶠ u in 𝓝 k, Real.sin u≠0 → runningR f u t=F u) : R f k t=F k := by
  by_cases hk : Real.sin k=0
  · rw [R,if_pos hk]
    have he' : (fun u => runningR f u t)=ᶠ[𝓝[≠] k] F := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,running_punctured k] with u he hu
      exact he hu
    exact ((hc.mono_left nhdsWithin_le_nhds).congr' he'.symm).limUnder_eq
  · rw [R,if_neg hk]
    exact he.self_of_nhds hk

lemma runningR_abs_time (f : Flux) (k t : ℝ) :
    runningR f k t=(∑ z∈tickRoots f k t, |elapsedSlope f k z|)/2 := by
  have h : (∑ z∈tickRoots f k t, |elapsedSlope f k z|)=
      (4*f.q:ℝ)/|Real.sin k| * ∑ z∈tickRoots f k t, |phaseSlope f k z| := by
    simp only [elapsedSlope,abs_mul,abs_div,abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ)≤4*f.q),Finset.mul_sum]
  rw [h,runningR]
  ring

lemma analytic_abs_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (hF : AnalyticAt ℝ F p) (hn : F p≠0) :
    AnalyticAt ℝ (fun x => |F x|) p := by
  rcases hn.lt_or_gt with hn | hp
  · apply hF.neg.congr
    filter_upwards [hF.continuousAt.eventually_lt_const hn] with x hx
    exact (abs_of_neg hx).symm
  · apply hF.congr
    filter_upwards [hF.continuousAt.eventually_const_lt hp] with x hx
    exact (abs_of_pos hx).symm

lemma R_analytic_of_running (f : Flux) (p : ℝ × ℝ) (F : ℝ × ℝ → ℝ)
    (hF : AnalyticAt ℝ F p)
    (he : ∀ᶠ kt in 𝓝 p, Real.sin kt.1≠0 → runningR f kt.1 kt.2=F kt) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) p := by
  apply hF.congr
  filter_upwards [hF.eventually_analyticAt,he.eventually_nhds] with kt hc he
  symm
  apply R_eq_of_running f kt.2 kt.1 (fun u => F (u,kt.2))
  · exact hc.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  · exact (continuousAt_id.prodMk continuousAt_const).tendsto.eventually he

lemma charts_R_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Flux) (a t : ℝ) (z₀ : ι → ℂ) (v₀ : ι → ℝ)
    (L : ∀ i, LocalClockChart f a t (z₀ i) (v₀ i))
    (hne : ∀ i, v₀ i≠0)
    (hi : ∀ᶠ kt : ℝ × ℝ in 𝓝 (a,t), Real.sin kt.1≠0 → Function.Injective (fun i => (L i).z kt))
    (he : ∀ᶠ kt : ℝ × ℝ in 𝓝 (a,t), Real.sin kt.1≠0 →
      tickRoots f kt.1 kt.2=Finset.univ.image (fun i => (L i).z kt)) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (a,t) := by
  classical
  let F : ℝ × ℝ → ℝ := fun kt => (∑ i, |(L i).speed kt|)/2
  have hF : AnalyticAt ℝ F (a,t) := by
    have hs : AnalyticAt ℝ (∑ i, fun kt => |(L i).speed kt|) (a,t) :=
      Finset.analyticAt_sum Finset.univ (fun i _ =>
        analytic_abs_of_ne (L i).analytic_speed (by rw [(L i).initial_speed]; exact hne i))
    simpa only [F,Finset.sum_apply] using hs.div_const (c := 2)
  apply R_analytic_of_running f (a,t) F hF
  have hr := eventually_all.mpr (fun i => (L i).running)
  filter_upwards [hi,he,hr] with kt hi he hr hk
  rw [runningR_abs_time,he hk,Finset.sum_image (by intro i _ j _ hij; exact hi hk hij)]
  change (∑ i, |elapsedSlope f kt.1 ((L i).z kt)|)/2=(∑ i, |(L i).speed kt|)/2
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hr i hk]

end HarperSquare.StopProofs
