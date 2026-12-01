import HarperSquare.ProveEdges.PositiveFourier
import HarperSquare.ProveEdges.CauchyLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set
namespace HarperSquare.ProveEdges

/-- Apply the Fourier estimate on radius r and let r increase to one,
as in the last sentence of Proposition 2.3, Step 2. -/
lemma disk_real_coefficient_bound (G : ℂ → ℂ) (g : ℝ → ℝ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ x ∈ band, G x = (g x:ℂ)) (h0 : G 0 = 1)
    (hp : ∀ z ∈ Metric.ball (0:ℂ) 1, 0 < (G z).re) (n : ℕ) (hn : 0 < n) :
    |taylor g n| ≤ 2 := by
  have hb (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : |r^n*taylor g n| ≤ 2 := by
    let F : ℂ → ℂ := fun z => G ((r:ℂ)*z)
    have hmem (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : (r:ℂ)*z ∈ Metric.ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
    have hF : DifferentiableOn ℂ F (Metric.closedBall 0 1) := by
      intro z hz
      have hm : DifferentiableAt ℂ (fun w : ℂ => (r:ℂ)*w) z := by fun_prop
      exact ((hG _ (hmem z hz)).differentiableAt.comp z
        hm).differentiableWithinAt
    have hF0 : AnalyticAt ℂ F 0 := by
      apply (hG 0 (by simp)).comp_of_eq (analyticAt_const.mul analyticAt_id)
      simp
    have hgr : AnalyticAt ℝ (fun x : ℝ => g (r*x)) 0 := by
      apply hg.comp_of_eq (analyticAt_const.mul analyticAt_id)
      simp
    have hgerm : ∀ᶠ x : ℝ in 𝓝 0, F x = (g (r*x):ℂ) := by
      have hc : Tendsto (fun x : ℝ => r*x) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun x : ℝ => r*x) := by fun_prop
        convert! hcont.tendsto (0:ℝ) using 1 <;> simp
      filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds
        (show (0:ℝ) ∈ band by constructor <;> norm_num))] with x hx
      simpa only [F, ← Complex.ofReal_mul] using heq (r*x) hx
    have hc := complexCoeff_real_taylor F (fun x => g (r*x)) hF0 hgr hgerm n
    rw [LayerProofs.taylor_dilation g r n] at hc
    simp only [smul_eq_mul] at hc
    have hcoef := positive_harmonic_coefficient_bound F hF
      (by dsimp [F]; simp [h0]) (fun z hz => (hp _ (hmem z (by
        rw [mem_closedBall_zero_iff, hz]))).le) n hn
    rw [hc] at hcoef
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hcoef
  have hlim : Tendsto (fun r : ℝ => |r^n*taylor g n|) (𝓝[<] (1:ℝ)) (𝓝 |taylor g n|) := by
    have hc : Continuous (fun r : ℝ => |r^n*taylor g n|) := by fun_prop
    simpa only [one_pow, one_mul] using
      (hc.tendsto (1:ℝ)).mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr
  exact hb r hr.1 hr.2

lemma unit_ball_mem_energySlit (z : ℂ) (hz : z ∈ Metric.ball 0 1) : z ∈ energySlit := by
  right
  exact Complex.abs_re_le_norm z |>.trans_lt (mem_ball_zero_iff.mp hz)

lemma positiveResponse_taylor (f : Flux) :
    taylor (g f) 0 = 1 ∧ (∀ n : ℕ, 1 ≤ n → |taylor (g f) n| ≤ 2) ∧
      ∀ x ∈ band, HasSum (fun n : ℕ => taylor (g f) n*x^n) (g f x) := by
  have hG : AnalyticOnNhd ℂ (positiveResponse f) (Metric.ball 0 1) :=
    fun z hz => positiveResponse_analytic f z (unit_ball_mem_energySlit z hz)
  have hg : AnalyticAt ℝ (g f) 0 := density_analytic f 0 (by constructor <;> norm_num)
  refine ⟨by simp [taylor, prop1_centre], ?_, ?_⟩
  · intro n hn
    exact disk_real_coefficient_bound (positiveResponse f) (g f) hG hg
      (fun x _ => positiveResponse_real f x) (positiveResponse_centre f)
      (fun z hz => positiveResponse_positive f z (unit_ball_mem_energySlit z hz)) n hn
  · exact real_taylor_hasSum_of_complex (positiveResponse f) (g f) hG hg
      (fun x _ => positiveResponse_real f x)

end HarperSquare.ProveEdges

