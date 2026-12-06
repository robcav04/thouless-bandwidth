import HarperSquare.PreprintCentral
import HarperSquare.Supplement
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Filter Set Metric
namespace HarperSquare.MainSteps

/-- Theorem 3.2(iv), conversion from scaled x coefficients to level t. -/
lemma layer_support (f : Flux) (ℓ : ℤ) (d : ℕ) (h : ¬Allowed d ℓ) :
    layerTaylor f ℓ d = 0 := by
  have hh := (Preprint.taylor_cost f ℓ d).1 h
  rw [Preprint.scaledLayerTaylor_eq_four_pow] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))

/-- Corollary 3.5 uses the leading incident-angle coefficient, evaluated
by Laplace's integral in Section 8, followed by the 4^d conversion. -/
lemma layer_ballistic (f : Flux) (d : ℕ) :
    (8*f.q:ℂ)^d*layerTaylor f (d:ℤ) d = (LegendreValue d (chi f):ℂ) := by
  have hh := Preprint.central_leading_coefficient f d
  rw [Preprint.scaledLayerTaylor_eq_four_pow,← mul_assoc,← mul_pow] at hh
  convert hh using 1 <;> congr 2 <;> ring

/-- Corollary 3.5: Cauchy/Weierstrass coefficient extraction from a
locally uniform complex Fourier sum. -/
lemma coefficient_limit {H : ℕ → ℂ → ℂ} {S : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0:ℂ) ∈ U)
    (hH : ∀ n, AnalyticOnNhd ℂ (H n) U)
    (hu : TendstoLocallyUniformlyOn H S atTop U) (d : ℕ) :
    Tendsto (fun n => complexCoeff (H n) d) atTop (𝓝 (complexCoeff S d)) := by
  have hj : ∀ j, TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (H n))
      (iteratedDeriv j S) atTop U ∧
      ∀ n, AnalyticOnNhd ℂ (iteratedDeriv j (H n)) U := by
    intro j
    induction j with
    | zero => exact ⟨hu,hH⟩
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv (Eventually.of_forall (fun n => (ih.2 n).differentiableOn)) hU,
        fun n => (ih.2 n).deriv⟩
  exact ((hj d).1.tendsto_at h0).div_const _

lemma coefficient_finset_sum (s : Finset ℤ) (F : ℤ → ℂ → ℂ)
    (hF : ∀ ℓ, AnalyticAt ℂ (F ℓ) 0) (d : ℕ) :
    complexCoeff (fun z => ∑ ℓ ∈ s, F ℓ z) d = ∑ ℓ ∈ s, complexCoeff (F ℓ) d := by
  unfold complexCoeff
  rw [iteratedDeriv_fun_sum (fun ℓ _ => (hF ℓ).contDiffAt)]
  rw [Finset.sum_div]

lemma physical_fourier_at_stop (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (∑' ℓ : ℤ, B f ℓ (4*x)) = (g f x:ℂ) := by
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; nlinarith [abs_lt.mpr hx]
  have ha (k : ℝ) : AnalyticAt ℝ (fun u : ℝ => (R f u (4*x):ℂ)) k := by
    have hline : AnalyticAt ℝ (fun u : ℝ => (u,4*x)) k :=
      analyticAt_id.prod analyticAt_const
    have hh := (LayerProofs.response_analytic f (k,4*x) ht).comp_of_eq hline rfl
    simpa only [Function.comp_apply] using! hh
  have hp : Function.Periodic (fun k : ℝ => (R f k (4*x):ℂ)) (2*Real.pi) :=
    fun k => congrArg Complex.ofReal (prop7.periodic f k (4*x) ht)
  have hh := StopProofs.clock_coeff_inversion (fun k : ℝ => (R f k (4*x):ℂ)) ha hp
  change (∑' ℓ : ℤ, B f ℓ (4*x)) = (R f 0 (4*x):ℂ) at hh
  rw [prop7.zero f x hx] at hh
  exact hh

/-- Corollary 3.5, first two displays: evaluate the locally uniform
Fourier series at k=0, extract degree d, then use the regular-coordinate
support theorem to discard |ℓ|>d. -/
theorem stopped_coefficients (f : Flux) (d : ℕ) :
    ((taylor (g f) d:ℝ):ℂ) = 4^d *
      ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) d, layerTaylor f ℓ d := by
  obtain ⟨ε,hε,F,hF,hm,hs,hu⟩ := Preprint.local_complex_fourier f
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by dsimp [r]; linarith
  let H : ℕ → ℂ → ℂ := fun n z => ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n, F ℓ z
  let S : ℂ → ℂ := fun z => ∑' ℓ : ℤ, F ℓ z
  have hH (n : ℕ) : AnalyticOnNhd ℂ (H n) (ball 0 r) := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro ℓ _
    exact hF ℓ z (ball_subset_ball hrε.le hz)
  have hu' : TendstoUniformlyOn H S atTop (closedBall 0 r) := by
    have hh := (hu r hr hrε).comp (fun z : ℂ => (z,(0:ℝ)))
    simpa only [H,S,Function.comp_def,Set.preimage_setOf_eq,mul_zero,phase,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Metric.closedBall,dist_zero_right] using hh
  have hloc := hu'.tendstoLocallyUniformlyOn.mono ball_subset_closedBall
  have hSa : AnalyticAt ℂ S 0 :=
    (hloc.differentiableOn (Eventually.of_forall (fun n => (hH n).differentiableOn))
      isOpen_ball).analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hreal : (fun x : ℝ => S x) =ᶠ[𝓝[≠] (0:ℝ)] (fun x => (g f x:ℂ)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hr one_pos)) (lt_min hr one_pos))] with x hx
    have hxε : |x| < ε := (abs_lt.mpr hx).trans_le ((min_le_left r 1).trans hrε.le)
    have hxb : x ∈ band := abs_lt.mp ((abs_lt.mpr hx).trans_le (min_le_right r 1))
    dsimp [S]
    simp_rw [hm _ x hxε]
    exact physical_fourier_at_stop f x hxb
  have hc : ContinuousAt (fun x : ℝ => (g f x:ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (density_analytic f 0 (by constructor <;> norm_num)).continuousAt
  have hcg := Preprint.complex_extension_taylor _ S hSa hc hreal d
  rw [LayerProofs.taylor_ofReal _ _ (density_analytic f 0 (by constructor <;> norm_num)).contDiffAt] at hcg
  have hcoeff (ℓ : ℤ) : complexCoeff (F ℓ) d = Preprint.scaledLayerTaylor f ℓ d := by
    symm
    apply Preprint.complex_extension_taylor _ _ (hF ℓ 0 (mem_ball_self hε))
      (Preprint.scaled_layer_continuous_zero f ℓ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : -ε < (0:ℝ)) hε)] with x hx
    exact hm ℓ x (abs_lt.mpr hx)
  have hlim := coefficient_limit isOpen_ball (mem_ball_self hr) hH hloc d
  have hevent : (fun n => complexCoeff (H n) d) =ᶠ[atTop]
      (fun _ => ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) d, Preprint.scaledLayerTaylor f ℓ d) := by
    filter_upwards [eventually_ge_atTop d] with n hn
    rw [coefficient_finset_sum _ F (fun ℓ => hF ℓ 0 (mem_ball_self hε)) d]
    simp_rw [hcoeff]
    symm
    apply Finset.sum_subset (by intro ℓ hℓ; simp only [Finset.mem_Icc] at *; omega)
    intro ℓ hℓ hnot
    apply (Preprint.taylor_cost f ℓ d).1
    simp only [Finset.mem_Icc] at hnot
    rintro ⟨j,hj⟩
    omega
  have heq := tendsto_nhds_unique (hlim.congr' hevent) tendsto_const_nhds
  rw [← hcg] at heq
  calc
    _ = ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) d, Preprint.scaledLayerTaylor f ℓ d := heq
    _ = _ := by
      simp_rw [Preprint.scaledLayerTaylor_eq_four_pow]
      rw [Finset.mul_sum]

end HarperSquare.MainSteps
