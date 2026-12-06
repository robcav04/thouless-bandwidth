import HarperSquare.EnergyAnalysis
import HarperSquare.ProveEdges.RootMotion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.EdgeSteps
open ProveEdges

/-- Proposition 9.2 Step 2e, factored below exterior finiteness: the
Rolle-exhausted critical point before the next central root has inward
curvature. The centre-root input is the earlier Lemma 2.2 interface. -/
lemma curvature_of_unique_critical_point (p : ℝ[X]) (c b s : ℝ)
    (hcb : c < b) (hs : s ≠ 0) (hc : p.derivative.eval c = 0)
    (hc2 : p.derivative.derivative.eval c ≠ 0) (hb : p.eval b = 0)
    (hp : 0 < s*p.eval c)
    (hcrit : ∀ y ∈ Ioo c b, p.derivative.eval y ≠ 0) :
    s*p.derivative.derivative.eval c < 0 := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope
    (fun t => s*p.eval t) (fun t => s*p.derivative.eval t) hcb
    (continuous_const.mul p.continuous).continuousOn (fun t _ => (p.hasDerivAt t).const_mul s)
  have hyneg : s*p.derivative.eval y < 0 := by
    rw [he, hb, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hcb)
  have hsign := (nonzero_constant_sign (fun t => s*p.derivative.eval t) (Ioo c b)
    ordConnected_Ioo (continuous_const.mul p.derivative.continuous).continuousOn
    (fun t ht => mul_ne_zero hs (hcrit t ht)) y hy).2 hyneg
  have hle : s*p.derivative.derivative.eval c ≤ 0 :=
    deriv_le_of_right_secants (fun t => s*p.derivative.eval t) c _ 0
      ((p.derivative.hasDerivAt c).const_mul s) (by
        filter_upwards [Ioo_mem_nhdsGT hcb] with t ht
        simp only [hc, mul_zero, sub_zero, zero_mul]
        exact (hsign t ht).le)
  exact lt_of_le_of_ne hle (mul_ne_zero hs hc2)

/-- Proposition 9.2, Step 2e: Rolle exhausts all q-1 critical points
between consecutive central roots. Each is simple, and the unique
critical point in its gap bends toward the band. -/
lemma touch_curvature_from_rolle (f : Flux)
    (hdeg : (P f).natDegree = f.q)
    (hcentre : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0) (s E : ℝ) (hs : s = -1 ∨ s = 1)
    (hlevel : (P f).eval E = 4*s) (hder : (P f).derivative.eval E = 0) :
    s*(P f).derivative.derivative.eval E < 0 := by
  obtain ⟨e, he, c, hinter, hcrit, hnon, _, _⟩ := rolle_count_of_roots f hdeg hcentre
  obtain ⟨i, rfl⟩ := (hcrit E).mp hder
  let b : Fin f.q := ⟨i.val+1, by have := i.isLt; omega⟩
  have hci := hinter i
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply curvature_of_unique_critical_point (P f) (c i) (e b) s hci.2 hs0
    hder (hnon i) (he b)
  · rw [hlevel]
    rcases hs with rfl | rfl <;> norm_num
  · intro y hy hzero
    obtain ⟨j, hj⟩ := (hcrit y).mp hzero
    by_cases hji : j ≤ i
    · have hh := c.monotone hji
      rw [hj] at hh
      exact (not_le_of_gt hy.1) hh
    · have hv : i.val+1 ≤ j.val := by
        have hh : ¬ j.val ≤ i.val := hji
        omega
      let j0 : Fin f.q := ⟨j.val, by have := j.isLt; omega⟩
      have heb : e b ≤ e j0 := e.monotone hv
      have hcj : e j0 < c j := (hinter j).1
      rw [hj] at hcj
      exact (not_lt_of_ge hy.2.le) (heb.trans_lt hcj)

end HarperSquare.EdgeSteps
