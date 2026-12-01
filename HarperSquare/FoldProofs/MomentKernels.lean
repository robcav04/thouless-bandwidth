import HarperSquare.FoldProofs.PolynomialL1
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem supported_continuous_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ closedBandᶜ=0) (c : ℝ → ℝ) (hc : Continuous c) : Integrable c μ := by
  simpa only [mul_one] using integrable_continuous_mul_supported μ (mem_ae_iff.mpr hs)
    (fun _ => (1:ℝ)) (integrable_const _) c hc

theorem measurable_polynomial_integral {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)] (hs : ∀ a, μ a closedBandᶜ=0)
    (hm : ∀ n : ℕ, Measurable (fun a => ∫ x, x^n ∂μ a)) (p : ℝ[X]) :
    Measurable (fun a => ∫ x, p.eval x ∂μ a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (a : α) : (∫ x, (p+q).eval x ∂μ a)=(∫ x, p.eval x ∂μ a)+(∫ x, q.eval x ∂μ a) := by
      simp only [eval_add]
      exact integral_add (supported_continuous_integrable _ (hs a) _ p.continuous)
        (supported_continuous_integrable _ (hs a) _ q.continuous)
    simp_rw [he]
    exact hp.add hq
  | monomial n c =>
    simp only [eval_monomial,integral_const_mul]
    exact (hm n).const_mul c

theorem measurable_continuous_integral_of_moments {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)] (hs : ∀ a, μ a closedBandᶜ=0)
    (hm : ∀ n : ℕ, Measurable (fun a => ∫ x, x^n ∂μ a))
    (c : ℝ → ℝ) (hc : Continuous c) : Measurable (fun a => ∫ x, c x ∂μ a) := by
  have happrox (n : ℕ) : ∃ p : ℝ[X], ∀ x ∈ Icc (-1:ℝ) 1,
      |p.eval x-c x|<(1:ℝ)/(n+1) :=
    exists_polynomial_near_of_continuousOn (-1) 1 c hc.continuousOn _ (by positivity)
  choose p hp using happrox
  apply measurable_of_tendsto_metrizable (f := fun n a => ∫ x, (p n).eval x ∂μ a)
    (fun n => measurable_polynomial_integral μ hs hm (p n))
  apply tendsto_pi_nhds.mpr
  intro a
  have ha : ∀ᵐ x ∂μ a, x ∈ closedBand := mem_ae_iff.mpr (hs a)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn : ContinuousOn (fun x => ‖c x‖) closedBand)
  refine tendsto_integral_of_dominated_convergence (fun _ => C+1)
    (fun n => (p n).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ha] with x hx
    have hε : (1:ℝ)/(n+1) ≤ 1 := (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hb : ‖c x‖ ≤ C := hC ⟨x,hx,rfl⟩
    have hh := hp n x hx
    rw [Real.norm_eq_abs] at hb ⊢
    linarith [abs_sub_abs_le_abs_sub ((p n).eval x) (c x)]
  · filter_upwards [ha] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using (hp n x hx).le)
    simpa only [Nat.cast_add,Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat

end HarperSquare.FoldProofs
