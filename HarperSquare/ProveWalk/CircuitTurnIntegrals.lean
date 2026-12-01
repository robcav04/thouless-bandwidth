import HarperSquare.ProveWalk.CircuitPositiveRanks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Proposition 7.3 Step 3: the q momentum turns of the
increasing circuit sum all increasing branches once in the Fourier scan.
This is the physical-boundary integral before the contour shift. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma integral_n_turns (F : ℝ → ℂ) (hc : Continuous F) (L : ℝ) (n : ℕ) :
    (∫ k in (0:ℝ)..L*n, F k) = ∑ i : Fin n, ∫ k in (0:ℝ)..L, F (k+L*i.val) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := fun j : ℕ => L*j) (n := n) (fun j hj => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero,mul_zero] at hsum
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  have he : L*((i.val+1:ℕ):ℝ) = L+L*i.val := by push_cast; ring
  rw [he]

lemma PhysicalCircuitData.full_turn_scan_integral {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (hp : ∀ k, 0 < C.speed m k) (n : ℕ) :
    (∫ k in (0:ℝ)..(2*Real.pi*f.q), phase (-k)^n*(C.speed m k:ℂ)) =
      ∫ k in (0:ℝ)..(2*Real.pi), phase (-k)^n*(R f k (4*x):ℂ) := by
  have hcPhase : Continuous (fun k : ℝ => phase (-k)) := by
    unfold phase
    fun_prop
  have hcSpeed (j : Fin (2*f.q)) : Continuous (fun k : ℝ => (C.speed j k:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr (fun k => (C.charts j k).2.1.continuousAt))
  have hc : Continuous (fun k : ℝ => phase (-k)^n*(C.speed m k:ℂ)) := (hcPhase.pow n).mul (hcSpeed m)
  rw [integral_n_turns _ hc (2*Real.pi) f.q]
  have he (i : Fin f.q) :
      (fun k : ℝ => phase (-(k+2*Real.pi*i.val))^n*(C.speed m (k+2*Real.pi*i.val):ℂ)) =
        (fun k : ℝ => phase (-k)^n*(C.speed ((Preprint.rankMonodromy f)^[i.val] m) k:ℂ)) := by
    funext k
    rw [momentum_phase_add_turn,(C.turn_iterate m i.val k).2]
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro k hk
    change (∑ i : Fin f.q, phase (-k)^n*(C.speed ((Preprint.rankMonodromy f)^[i.val] m) k:ℂ)) = _
    rw [← Finset.mul_sum]
    congr 1
    rw [← Complex.ofReal_sum,C.scan_rank_sum hx m hp k]
  · intro i hi
    exact ((hcPhase.pow n).mul (hcSpeed _)).intervalIntegrable _ _

end HarperSquare.ProveWalk
