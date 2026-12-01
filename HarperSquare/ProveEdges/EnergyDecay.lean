import HarperSquare.ProveEdges.EnergyContour
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics

noncomputable section
open scoped Topology
open Polynomial Filter Asymptotics MeasureTheory Set Bornology
namespace HarperSquare.ProveEdges

/-- The degree at least two decay used in the upper energy contour in
Proposition 2.3, Step 1. -/
lemma polynomial_inverse_quadratic_decay (p : ℂ[X]) (hd : 2 ≤ p.natDegree) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ w : ℂ, B ≤ ‖w‖ →
      ‖(p.eval w)⁻¹‖ ≤ C/‖w‖^2 := by
  have hdeg : (X^2 : ℂ[X]).degree ≤ p.degree := by
    rw [degree_X_pow, degree_eq_natDegree (by intro h; simp [h] at hd)]
    exact_mod_cast hd
  have ho := (Polynomial.isBigO_cobounded_of_degree_le hdeg).inv_rev
    ((eventually_cobounded_le_norm (E := ℂ) 1).mono (fun w hw hz => by
      have hn : w ≠ 0 := by intro h; simp [h] at hw; norm_num at hw
      simp only [eval_pow, eval_X, pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)] at hz
      exact (hn hz).elim))
  obtain ⟨C, hC, hb⟩ := ho.exists_pos
  obtain ⟨B, _, hB⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hb.bound
  refine ⟨C, max B 1, hC, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw
  have hh := hB ((le_max_left B 1).trans hw)
  simpa only [eval_pow, eval_X, norm_inv, norm_pow, div_eq_mul_inv] using hh

lemma polynomial_inverse_integrable (p : ℂ[X]) (hd : 2 ≤ p.natDegree)
    (hr : ∀ E : ℝ, p.eval (E:ℂ) ≠ 0) :
    Integrable (fun E : ℝ => (p.eval (E:ℂ))⁻¹) := by
  have hc : Continuous (fun E : ℝ => (p.eval (E:ℂ))⁻¹) :=
    (p.continuous.comp Complex.continuous_ofReal).inv₀ hr
  let Q : ℂ[X] := 1+X^2
  have hQ : Q.degree ≤ p.degree := by
    have hle : Q.degree ≤ (2:ℕ) := by
      dsimp [Q]
      compute_degree
    exact hle.trans (by
      rw [degree_eq_natDegree (by intro h; simp [h] at hd)]
      exact_mod_cast hd)
  have hne : ∀ᶠ w : ℂ in cobounded ℂ, Q.eval w ≠ 0 :=
    ((Q.tendsto_norm_atTop (by
        have he : Q.degree = 2 := by dsimp [Q]; compute_degree <;> norm_num
        rw [he]; norm_num)
      tendsto_norm_cobounded_atTop).eventually (eventually_gt_atTop 0)).mono
        (fun w h => norm_pos_iff.mp h)
  have ho := (Polynomial.isBigO_cobounded_of_degree_le hQ).inv_rev
    (hne.mono (fun _ hw hz => (hw hz).elim))
  have hcast : Tendsto Complex.ofReal (cocompact ℝ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [Complex.norm_real] using (tendsto_norm_cocompact_atTop (E := ℝ))
  have ho' := ho.comp_tendsto hcast
  have hi : Integrable (fun E : ℝ => (Q.eval (E:ℂ))⁻¹) := by
    convert integrable_inv_one_add_sq.ofReal using 1
    ext E
    simp [Q]
  exact hc.locallyIntegrable.integrable_of_isBigO_cocompact ho' (hi.integrableAtFilter _)

lemma energy_upper_arc_vanishes (p : ℂ[X]) (hd : 2 ≤ p.natDegree) :
    Tendsto (fun R : ℝ => energyArc (fun w => (p.eval w)⁻¹) R 0 Real.pi)
      atTop (𝓝 0) := by
  obtain ⟨C, B, hC, hB, hb⟩ := polynomial_inverse_quadratic_decay p hd
  apply squeeze_zero_norm' (a := fun R : ℝ => C/R*Real.pi)
  · filter_upwards [eventually_ge_atTop B] with R hR
    have hRp := hB.trans_le hR
    apply (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (show C/R*|Real.pi-0| = C/R*Real.pi by rw [sub_zero, abs_of_pos Real.pi_pos])
    intro θ _
    have hn : ‖circleMap 0 R θ‖ = R := by
      rw [norm_circleMap_zero, abs_of_pos hRp]
    rw [norm_mul, norm_mul, hn, Complex.norm_I, mul_one]
    have hh := hb (circleMap 0 R θ) (by rwa [hn])
    rw [hn] at hh
    calc
      _ ≤ R*(C/R^2) := mul_le_mul_of_nonneg_left hh hRp.le
      _ = C/R := by field_simp; <;> ring
  · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const Real.pi

end HarperSquare.ProveEdges
