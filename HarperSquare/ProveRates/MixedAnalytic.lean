import HarperSquare.ProveRates.AngularFourier
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.Preprint

def mixedLevelJet (F : ℂ × ℝ → ℂ) : ℕ → ℂ × ℝ → ℂ
  | 0 => F
  | n+1 => fun p => deriv (fun z => mixedLevelJet F n (z,p.2)) p.1

def jointLevelJet (G : ℂ × ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => G
  | n+1 => fun p => fderiv ℂ (jointLevelJet G n) p (1,0)

lemma mixedLevelJet_congr (F G : ℂ × ℝ → ℂ) (p : ℂ × ℝ)
    (he : F =ᶠ[𝓝 p] G) (n : ℕ) : mixedLevelJet F n =ᶠ[𝓝 p] mixedLevelJet G n := by
  induction n with
  | zero => exact he
  | succ n ih =>
    filter_upwards [ih.eventually_nhds] with q hq
    have hm : Tendsto (fun z : ℂ => (z,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    have he' : (fun z => mixedLevelJet F n (z,q.2)) =ᶠ[𝓝 q.1]
        (fun z => mixedLevelJet G n (z,q.2)) := hm.eventually hq
    exact he'.deriv_eq

lemma jointLevelJet_analytic (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hG : AnalyticAt ℂ G p) (n : ℕ) : AnalyticAt ℂ (jointLevelJet G n) p := by
  induction n with
  | zero => exact hG
  | succ n ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)).analyticAt _).comp ih.fderiv

lemma jointLevelJet_hasDerivAt (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hG : AnalyticAt ℂ G p) (n : ℕ) :
    HasDerivAt (fun z : ℂ => jointLevelJet G n (z,p.2)) (jointLevelJet G (n+1) p) p.1 := by
  simpa only [Function.comp_def,jointLevelJet] using!
    (jointLevelJet_analytic G p hG n).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

lemma mixedLevelJet_joint (G : ℂ × ℂ → ℂ) (p : ℂ × ℝ)
    (hG : AnalyticAt ℂ G (p.1,(p.2:ℂ))) (n : ℕ) :
    mixedLevelJet (fun q : ℂ × ℝ => G (q.1,(q.2:ℂ))) n =ᶠ[𝓝 p]
      (fun q : ℂ × ℝ => jointLevelJet G n (q.1,(q.2:ℂ))) := by
  induction n generalizing p with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    have hm : Tendsto (fun q : ℂ × ℝ => (q.1,(q.2:ℂ))) (𝓝 p) (𝓝 (p.1,(p.2:ℂ))) :=
      (show Continuous (fun q : ℂ × ℝ => (q.1,(q.2:ℂ))) from by fun_prop).continuousAt.tendsto
    have he := ih p hG
    filter_upwards [he.eventually_nhds,hm.eventually hG.eventually_analyticAt] with q hq hqa
    have hqm : Tendsto (fun z : ℂ => (z,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    change deriv (fun z => mixedLevelJet (fun q : ℂ × ℝ => G (q.1,(q.2:ℂ))) n (z,q.2)) q.1 = _
    have he' : (fun z => mixedLevelJet (fun q : ℂ × ℝ => G (q.1,(q.2:ℂ))) n (z,q.2)) =ᶠ[𝓝 q.1]
        (fun z => jointLevelJet G n (z,(q.2:ℂ))) := hqm.eventually hq
    rw [he'.deriv_eq]
    exact (jointLevelJet_hasDerivAt G (q.1,(q.2:ℂ)) hqa n).deriv

lemma mixedLevelJet_continuousAt (F : ℂ × ℝ → ℂ) (p : ℂ × ℝ)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      F =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) (n : ℕ) :
    ContinuousAt (mixedLevelJet F n) p := by
  obtain ⟨G,hG,he⟩ := hloc
  have he' := (mixedLevelJet_congr F _ p he n).trans (mixedLevelJet_joint G p hG n)
  have hc : ContinuousAt (fun q : ℂ × ℝ => jointLevelJet G n (q.1,(q.2:ℂ))) p :=
    ContinuousAt.comp (f := fun q : ℂ × ℝ => (q.1,(q.2:ℂ))) (g := jointLevelJet G n)
      (jointLevelJet_analytic G _ hG n).continuousAt
      (show ContinuousAt (fun q : ℂ × ℝ => (q.1,(q.2:ℂ))) p from by fun_prop)
  exact hc.congr he'.symm

lemma mixed_hasDerivAt (F : ℂ × ℝ → ℂ) (p : ℂ × ℝ)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      F =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) :
    HasDerivAt (fun z : ℂ => F (z,p.2)) (mixedLevelJet F 1 p) p.1 := by
  obtain ⟨G,hG,he⟩ := hloc
  have hm : Tendsto (fun z : ℂ => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hh : AnalyticAt ℂ (fun z : ℂ => G (z,(p.2:ℂ))) p.1 :=
    hG.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have he' : (fun z : ℂ => F (z,p.2)) =ᶠ[𝓝 p.1]
      (fun z => G (z,(p.2:ℂ))) := hm.eventually he
  exact (hh.differentiableAt.congr_of_eventuallyEq he').hasDerivAt

lemma mixed_angular_integral_analytic (F : ℂ × ℝ → ℂ) (R : ℝ)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ F =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ))))
    (a b : ℝ) (hab : a ≤ b) :
    AnalyticOnNhd ℂ (fun z => ∫ t in a..b, F (z,t)) (ball 0 R) := by
  have hc (n : ℕ) : ContinuousOn (mixedLevelJet F n) (ball 0 R ×ˢ (univ:Set ℝ)) := by
    intro p hp
    exact (mixedLevelJet_continuousAt F p
      (hloc p (by simpa only [mem_ball,dist_zero_right] using hp.1)) n).continuousWithinAt
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hn : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
  have hF (w : ℂ) (hw : ‖w‖ < R) : Continuous (fun t : ℝ => F (w,t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (mixedLevelJet_continuousAt F (w,t) (hloc (w,t) hw) 0).comp
      (continuousAt_const.prodMk continuousAt_id)
  exact (angular_integral_hasDerivAt (fun w t => F (w,t))
    (fun w t => mixedLevelJet F 1 (w,t)) R hF (hc 1)
    (fun w t hw => mixed_hasDerivAt F (w,t) (hloc (w,t) hw)) a b hab z hn).differentiableAt.differentiableWithinAt

end HarperSquare.Preprint
noncomputable section
open scoped Topology
open Set Metric Filter MeasureTheory
namespace HarperSquare.Preprint

lemma mixedLevelJet_local_extension (F : ℂ × ℝ → ℂ) (p : ℂ × ℝ)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      F =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) (n : ℕ) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      mixedLevelJet F n =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ))) := by
  obtain ⟨G,hG,he⟩ := hloc
  exact ⟨jointLevelJet G n,jointLevelJet_analytic G _ hG n,
    (mixedLevelJet_congr F _ p he n).trans (mixedLevelJet_joint G p hG n)⟩

lemma mixedLevelJet_eq_iteratedDeriv (F : ℂ × ℝ → ℂ) (n : ℕ) (z : ℂ) (a : ℝ) :
    mixedLevelJet F n (z,a) = iteratedDeriv n (fun w => F (w,a)) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    change deriv (fun w => mixedLevelJet F n (w,a)) z = _
    congr 1
    exact funext ih

lemma mixed_angular_integral_iteratedDeriv (F : ℂ × ℝ → ℂ) (R : ℝ)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ F =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ))))
    (a b : ℝ) (hab : a ≤ b) (n : ℕ) (z : ℂ) (hz : ‖z‖ < R) :
    iteratedDeriv n (fun w => ∫ t in a..b, F (w,t)) z =
      ∫ t in a..b, iteratedDeriv n (fun w => F (w,t)) z := by
  have hstep (n : ℕ) (w : ℂ) (hw : ‖w‖ < R) :
      HasDerivAt (fun v => ∫ t in a..b, mixedLevelJet F n (v,t))
        (∫ t in a..b, mixedLevelJet F (n+1) (w,t)) w := by
    apply angular_integral_hasDerivAt
      (fun v t => mixedLevelJet F n (v,t)) (fun v t => mixedLevelJet F (n+1) (v,t)) R
      (fun v hv => continuous_iff_continuousAt.mpr (fun t =>
        (mixedLevelJet_continuousAt F (v,t) (hloc (v,t) hv) n).comp
          (continuousAt_const.prodMk continuousAt_id))) ?_ ?_ a b hab w hw
    · intro p hp
      exact (mixedLevelJet_continuousAt F p
        (hloc p (by simpa only [mem_ball,dist_zero_right] using hp.1)) (n+1)).continuousWithinAt
    · intro v t hv
      exact mixed_hasDerivAt (mixedLevelJet F n) (v,t)
        (mixedLevelJet_local_extension F (v,t) (hloc (v,t) hv) n)
  have hi (n : ℕ) : ∀ z : ℂ, ‖z‖ < R →
      iteratedDeriv n (fun w => ∫ t in a..b, F (w,t)) z =
        ∫ t in a..b, mixedLevelJet F n (z,t) := by
    induction n with
    | zero => intro z hz; rfl
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv n (fun w => ∫ t in a..b, F (w,t)) =ᶠ[𝓝 z]
          (fun w => ∫ t in a..b, mixedLevelJet F n (w,t)) := by
        filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hz : z ∈ ball (0:ℂ) R)] with w hw
        exact ih w (by simpa only [mem_ball,dist_zero_right] using hw)
      rw [he.deriv_eq]
      exact (hstep n z hz).deriv
  rw [hi n z hz]
  apply intervalIntegral.integral_congr
  intro t _
  exact mixedLevelJet_eq_iteratedDeriv F n z t

end HarperSquare.Preprint

