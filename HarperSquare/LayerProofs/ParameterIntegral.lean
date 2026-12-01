import HarperSquare.Clock
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HarperSquare.LayerProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def levelJet (F : ℝ × ℝ → E) : ℕ → ℝ × ℝ → E
  | 0 => F
  | n+1 => fun p => fderiv ℝ (levelJet F n) p (0,1)

theorem levelJet_analytic {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (p : ℝ × ℝ)
    (hp : |p.2| < 4) : AnalyticAt ℝ (levelJet F n) p := by
  induction n with
  | zero => exact hF p hp
  | succ n ih =>
    exact ((ContinuousLinearMap.apply ℝ E (0,1)).analyticAt _).comp ih.fderiv

theorem levelJet_hasDerivAt {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (k t : ℝ)
    (ht : |t| < 4) : HasDerivAt (fun v => levelJet F n (k,v)) (levelJet F (n+1) (k,t)) t := by
  simpa only [Function.comp_def, levelJet] using
    (levelJet_analytic hF n (k,t) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t k).prodMk (hasDerivAt_id t))

theorem levelJet_eq_iteratedDeriv {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (k t : ℝ)
    (ht : |t| < 4) : levelJet F n (k,t) = iteratedDeriv n (fun v => F (k,v)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : (fun v => levelJet F n (k,v)) =ᶠ[𝓝 t]
        iteratedDeriv n (fun v => F (k,v)) := by
      filter_upwards [(isOpen_Ioo.mem_nhds (abs_lt.mp ht))] with v hv
      exact ih v (abs_lt.mpr hv)
    rw [← he.deriv_eq]
    exact (levelJet_hasDerivAt hF n k t ht).deriv.symm

theorem levelJet_continuous_k {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (t : ℝ) (ht : |t| < 4) :
    Continuous (fun k => levelJet F n (k,t)) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have hpair : ContinuousAt (fun x : ℝ => (x,t)) k := by fun_prop
  exact ContinuousAt.comp (f := fun x : ℝ => (x,t)) (g := levelJet F n)
    (levelJet_analytic hF n (k,t) ht).continuousAt hpair

theorem levelJet_integral_hasDerivAt {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (t : ℝ) (ht : |t| < 2) :
    HasDerivAt (fun v => ∫ k in a..b, levelJet F n (k,v))
      (∫ k in a..b, levelJet F (n+1) (k,t)) t := by
  have hc : ContinuousOn (levelJet F (n+1)) (Icc a b ×ˢ Icc (-2:ℝ) 2) := by
    intro p hp
    exact (levelJet_analytic hF _ p (by
      rcases hp with ⟨_,hp⟩
      rw [abs_lt]
      constructor <;> linarith [hp.1,hp.2])).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hmeas (v : ℝ) (hv : |v| < 4) :
      AEStronglyMeasurable (fun k => levelJet F n (k,v)) (volume.restrict (Ioc a b)) :=
    (levelJet_continuous_k hF n v hv).aestronglyMeasurable
  have h_int : Integrable (fun k => levelJet F n (k,t)) (volume.restrict (Ioc a b)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((levelJet_continuous_k hF n t (ht.trans (by norm_num))).intervalIntegrable a b)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v k => levelJet F n (k,v)) (F' := fun v k => levelJet F (n+1) (k,v))
    (μ := volume.restrict (Ioc a b)) (bound := fun _ => C)
    (s := Ioo (-2:ℝ) 2)
    (isOpen_Ioo.mem_nhds (abs_lt.mp ht))
    (by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with v hv
      exact hmeas v (by rw [abs_lt]; constructor <;> linarith [hv.1,hv.2]))
    h_int
    ((levelJet_continuous_k hF (n+1) t (ht.trans (by norm_num))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
      intro v hv
      exact hC (k,v) ⟨⟨hk.1.le,hk.2⟩,⟨hv.1.le,hv.2.le⟩⟩)
    (integrable_const C)
    (by
      filter_upwards with k
      intro v hv
      exact levelJet_hasDerivAt hF n k v (by rw [abs_lt]; constructor <;> linarith [hv.1,hv.2]))
  simpa only [intervalIntegral.integral_of_le hab] using hderiv.2

theorem iteratedDeriv_parameter_integral {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2| < 4 → AnalyticAt ℝ F p) (n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (t : ℝ) (ht : |t| < 2) :
    iteratedDeriv n (fun v => ∫ k in a..b, F (k,v)) t =
      ∫ k in a..b, iteratedDeriv n (fun v => F (k,v)) t := by
  have hj : ∀ n t, |t| < 2 →
      iteratedDeriv n (fun v => ∫ k in a..b, F (k,v)) t =
        ∫ k in a..b, levelJet F n (k,t) := by
    intro n
    induction n with
    | zero => intro t ht; rfl
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv n (fun v => ∫ k in a..b, F (k,v)) =ᶠ[𝓝 t]
          (fun v => ∫ k in a..b, levelJet F n (k,v)) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with v hv
        exact ih v (abs_lt.mpr hv)
      rw [he.deriv_eq]
      exact (levelJet_integral_hasDerivAt hF n a b hab t ht).deriv
  rw [hj n t ht]
  apply intervalIntegral.integral_congr
  intro k hk
  exact levelJet_eq_iteratedDeriv hF n k t (ht.trans (by norm_num))

end HarperSquare.LayerProofs
