import HarperSquare.LayerProofs.FourierStop
import HarperSquare.LayerProofs.CauchyFourier
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveEdges

lemma iteratedDeriv_real_restriction (G : ℂ → ℂ) (n : ℕ) (x : ℝ)
    (hG : AnalyticAt ℂ G (x:ℂ)) :
    iteratedDeriv n (fun t : ℝ => G t) x = iteratedDeriv n G (x:ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have heq : (fun t : ℝ => iteratedDeriv n (fun u : ℝ => G u) t) =ᶠ[𝓝 x]
        (fun t : ℝ => iteratedDeriv n G t) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hG.eventually_analyticAt]
        with t ht
      exact ih t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ, heq.deriv_eq]
    simpa only [← iteratedDeriv_eq_iterate] using
      (hG.iterated_deriv n).differentiableAt.hasDerivAt.comp_ofReal.deriv

lemma complexCoeff_real_taylor (G : ℂ → ℂ) (g : ℝ → ℝ)
    (hG : AnalyticAt ℂ G 0) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ᶠ x : ℝ in 𝓝 0, G x = (g x:ℂ)) (n : ℕ) :
    complexCoeff G n = ((taylor g n:ℝ):ℂ) := by
  have heq' : (fun x : ℝ => G x) =ᶠ[𝓝 0] (fun x : ℝ => (g x:ℂ)) := heq
  have hd := heq'.iteratedDeriv_eq n
  have hr := iteratedDeriv_real_restriction G n 0 (by simpa using hG)
  have ht := LayerProofs.taylor_ofReal g n hg.contDiffAt
  unfold taylor at ht
  unfold complexCoeff
  rw [← Complex.ofReal_zero, ← hr, hd]
  simpa only [taylor, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm] using ht

lemma real_taylor_hasSum_of_complex (G : ℂ → ℂ) (g : ℝ → ℝ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (hg : AnalyticAt ℝ g 0)
    (heq : ∀ x ∈ band, G x = (g x:ℂ)) (x : ℝ) (hx : x ∈ band) :
    HasSum (fun n : ℕ => taylor g n*x^n) (g x) := by
  have h0 : (0:ℂ) ∈ Metric.ball 0 1 := by simp
  have hgerm : ∀ᶠ t : ℝ in 𝓝 0, G t = (g t:ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)] with t ht
    exact heq t ht
  have hc (n : ℕ) : complexCoeff G n = ((taylor g n:ℝ):ℂ) :=
    complexCoeff_real_taylor G g (hG 0 h0) hg hgerm n
  have hcx : (x:ℂ) ∈ Metric.ball 0 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have hh := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hG.differentiableOn hcx)
  have hterm (n : ℕ) : (((n.factorial:ℂ)⁻¹)*((x:ℂ)-0)^n*iteratedDeriv n G 0).re =
      taylor g n*x^n := by
    have hcoeff : ((n.factorial:ℂ)⁻¹)*iteratedDeriv n G 0 = ((taylor g n:ℝ):ℂ) := by
      simpa only [complexCoeff, div_eq_mul_inv, mul_comm] using hc n
    rw [sub_zero, mul_right_comm, hcoeff, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  simpa only [smul_eq_mul, ← mul_assoc, hterm, heq x hx, Complex.ofReal_re] using hh

end HarperSquare.ProveEdges

