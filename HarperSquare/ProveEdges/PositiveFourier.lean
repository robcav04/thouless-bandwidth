import HarperSquare.ProveEdges.TaylorBridge
import HarperSquare.Parity
import HarperSquare.KernelIntegral
import HarperSquare.ExteriorTools
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology ComplexConjugate
open Set MeasureTheory Complex
namespace HarperSquare.ProveEdges

/-- A local copy of `HarperSquare.phase_conjugate` (in `Reduction`), so that this module does not
import Reduction. -/
private lemma edges_phase_conjugate (a : ℝ) : conj (phase a) = phase (-a) := by
  simp [phase, ← Complex.exp_conj]

/-- Proposition 2.3, Step 2: the positive harmonic boundary value has
mean one; its nonconstant Fourier coefficient is half the holomorphic
coefficient and has modulus at most its mean. -/
lemma positive_harmonic_coefficient_bound (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 1)) (h0 : G 0 = 1)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (G z).re) (n : ℕ) (hn : 0 < n) :
    ‖complexCoeff G n‖ ≤ 2 := by
  let F : ℝ → ℂ := fun θ => G (phase θ)
  have hF : Continuous F := hG.continuousOn.comp_continuous
    (by unfold phase; fun_prop) (fun θ => by
      simp only [mem_closedBall_zero_iff, LayerProofs.phase_norm, le_refl])
  have hi : IntervalIntegrable F volume 0 (2*Real.pi) := hF.intervalIntegrable _ _
  have hip : IntervalIntegrable (fun θ => phase ((n:ℝ)*θ)*F θ) volume 0 (2*Real.pi) :=
    ((by unfold phase; fun_prop : Continuous (fun θ : ℝ => phase ((n:ℝ)*θ))).mul hF).intervalIntegrable _ _
  have him : IntervalIntegrable (fun θ => phase (-(n:ℝ)*θ)*F θ) volume 0 (2*Real.pi) :=
    ((by unfold phase; fun_prop : Continuous (fun θ : ℝ => phase (-(n:ℝ)*θ))).mul hF).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun θ => phase (-(n:ℝ)*θ)*conj (F θ)) volume 0 (2*Real.pi) :=
    ((by unfold phase; fun_prop : Continuous (fun θ : ℝ => phase (-(n:ℝ)*θ))).mul
      (Complex.continuous_conj.comp hF)).intervalIntegrable _ _
  have hk : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hmean : (∫ θ in (0:ℝ)..2*Real.pi, F θ) = (2*Real.pi:ℂ) := by
    have hh := LayerProofs.cauchy_fourier_coefficient G hG 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, show phase 0 = 1 by simp [phase], one_mul,
      complexCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, h0] at hh
    have he := congrArg (fun w : ℂ => (2*Real.pi:ℂ)*w) hh
    simpa only [← mul_assoc, mul_inv_cancel₀ hk, one_mul, mul_one] using he
  have hmeanre : (∫ θ in (0:ℝ)..2*Real.pi, (F θ).re) = 2*Real.pi := by
    have he : (∫ θ in (0:ℝ)..2*Real.pi, (F θ).re) =
        (∫ θ in (0:ℝ)..2*Real.pi, F θ).re := intervalIntegral.intervalIntegral_re hi
    rw [he, hmean]
    simp
  have hplus : (∫ θ in (0:ℝ)..2*Real.pi, phase ((n:ℝ)*θ)*F θ) = 0 := by
    have hh := LayerProofs.cauchy_positive_mean_zero G hG n hn
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hk)
  have hconj : (∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*conj (F θ)) = 0 := by
    have hh := congrArg conj hplus
    simp only [← intervalIntegral.intervalIntegral_conj, map_mul, edges_phase_conjugate,
      neg_mul, map_zero] at hh
    simpa only [neg_mul] using hh
  have htwore (w : ℂ) : (2:ℂ)*(w.re:ℂ) = w+conj w := by
    apply Complex.ext <;> simp <;> ring
  have hsum : 2*(∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*((F θ).re:ℂ)) =
      ∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*F θ := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ θ in (0:ℝ)..2*Real.pi,
          phase (-(n:ℝ)*θ)*F θ+phase (-(n:ℝ)*θ)*conj (F θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        rw [show (2:ℂ)*(phase (-(n:ℝ)*θ)*(F θ).re) =
            phase (-(n:ℝ)*θ)*(2*(F θ).re) by ring, htwore]
        ring
      _ = _ := by rw [intervalIntegral.integral_add him hic, hconj, add_zero]
  have hnorm : ‖∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*((F θ).re:ℂ)‖ ≤ 2*Real.pi := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi, (F θ).re := by
        apply intervalIntegral.norm_integral_le_of_norm_le (by positivity) _
          ((Complex.continuous_re.comp hF).intervalIntegrable _ _)
        apply Filter.Eventually.of_forall
        intro θ _
        rw [norm_mul, LayerProofs.phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hp _ (LayerProofs.phase_norm θ))]
        exact le_rfl
      _ = 2*Real.pi := hmeanre
  have hc := LayerProofs.cauchy_fourier_coefficient G hG n
  rw [← hc, ← hsum, norm_mul, norm_inv]
  have hkNorm : ‖(2*Real.pi:ℂ)‖ = 2*Real.pi := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hkNorm, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (2*Real.pi)⁻¹*(2*(2*Real.pi)) := by gcongr
    _ = 2 := by field_simp

end HarperSquare.ProveEdges

