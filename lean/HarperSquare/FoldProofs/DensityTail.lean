import HarperSquare.Core
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem polynomial_far_lower (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ E : ℝ, B ≤ |E| → c ≤ |p.eval E| := by
  by_cases hd : p.natDegree=0
  · have he : p=C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have hc : p.coeff 0 ≠ 0 := by intro hz; rw [hz, C_0] at he; exact hp he
    refine ⟨1, |p.coeff 0|, by norm_num, abs_pos.mpr hc, ?_⟩
    intro E _
    conv_rhs => rw [he, eval_C]
  · have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have hcompact : IsCompact (p.eval ⁻¹' Icc (-1:ℝ) 1) :=
      (p.isProperMap_eval hd').isCompact_preimage isCompact_Icc
    obtain ⟨B, hB, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0:ℝ)
    refine ⟨B+1, 1, by positivity, by norm_num, ?_⟩
    intro E hE
    by_contra hh
    have hx : p.eval E ∈ Icc (-1:ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge hh))
    have hb : |E| < B := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball hx
    linarith

theorem large_level_derivative_bound (p : ℝ[X]) (hd : p.derivative ≠ 0) :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧ ∀ y : ℝ, T ≤ |y| →
      ∀ E : ℝ, p.eval E=4*y → c ≤ |p.derivative.eval E| := by
  obtain ⟨B, c, hB, hc, hfar⟩ := polynomial_far_lower p.derivative hd
  have hcompact : IsCompact (p.eval '' Icc (-B) B) := isCompact_Icc.image p.continuous
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 (0:ℝ)
  refine ⟨R+1, c, by positivity, hc, ?_⟩
  intro y hy E he
  apply hfar E
  by_contra hh
  have hEB : E ∈ Icc (-B) B := abs_le.mp (le_of_lt (lt_of_not_ge hh))
  have hb : |p.eval E| < R := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball ⟨E, hEB, rfl⟩
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)] at hb
  linarith

theorem density_bound_of_derivatives (f : Flux) (hdeg : (P f).natDegree=f.q)
    (y c : ℝ) (hc : 0 < c)
    (hroot : ∀ e ∈ levelRoots f y, c ≤ |(P f).derivative.eval e|) :
    g f y ≤ (f.q:ℝ)^2/c := by
  classical
  have hcard : (levelRoots f y).card ≤ f.q := by
    calc
      _ ≤ (P f-C (4*y)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P f-C (4*y)).natDegree := Polynomial.card_roots' _
      _ = f.q := natDegree_sub_C.trans hdeg
  unfold g
  calc
    _ ≤ ∑ e ∈ levelRoots f y, (f.q:ℝ)/c := by
      apply Finset.sum_le_sum
      intro e he
      unfold rootWeight
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc (hroot e he)
    _ = ((levelRoots f y).card:ℝ)*((f.q:ℝ)/c) := by simp
    _ ≤ (f.q:ℝ)*((f.q:ℝ)/c) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by positivity)
    _ = _ := by ring

end HarperSquare.FoldProofs
