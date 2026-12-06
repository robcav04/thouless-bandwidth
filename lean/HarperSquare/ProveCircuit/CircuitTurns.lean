import HarperSquare.ProveCircuit.Ranks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The q-turn and elapsed-time assembly at the end of Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set MeasureTheory HarperSquare.Preprint
namespace HarperSquare.ProveCircuit

lemma rank_injective (f : Flux) : Function.Injective (rankMonodromy f) := by
  intro i j hij
  have h := congrArg ((rankMonodromy f)^[f.q-1]) hij
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at h
  have hq : (f.q-1).succ = f.q := by have := f.q_pos; omega
  rw [hq] at h
  rw [(rank_returns f f.q i).mpr (dvd_refl _),(rank_returns f f.q j).mpr (dvd_refl _)] at h
  exact h

lemma rank_orbit_index_injective (f : Flux) (m : Fin (2*f.q)) :
    Function.Injective (fun n : Fin f.q => (rankMonodromy f)^[n.val] m) := by
  intro a b hab
  have h1 := Function.iterate_cancel (rank_injective f) hab
  have h2 := Function.iterate_cancel (rank_injective f) hab.symm
  have d1 := (rank_returns f (a.val-b.val) m).mp h1
  have d2 := (rank_returns f (b.val-a.val) m).mp h2
  have e1 := Nat.eq_zero_of_dvd_of_lt d1 (lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)
  have e2 := Nat.eq_zero_of_dvd_of_lt d2 (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
  apply Fin.ext
  omega

lemma rank_iterate_mod (f : Flux) (m : Fin (2*f.q)) (n : ℕ) :
    (rankMonodromy f)^[n % f.q] m = (rankMonodromy f)^[n] m := by
  have hr := (rank_returns f (f.q*(n/f.q)) m).mpr (dvd_mul_right _ _)
  calc
    _ = (rankMonodromy f)^[n % f.q] ((rankMonodromy f)^[f.q*(n/f.q)] m) := by rw [hr]
    _ = (rankMonodromy f)^[n % f.q+f.q*(n/f.q)] m := (Function.iterate_add_apply _ _ _ _).symm
    _ = _ := by rw [Nat.mod_add_div]

lemma rank_orbit_range (f : Flux) (m j : Fin (2*f.q)) :
    (∃ n : Fin f.q, (rankMonodromy f)^[n.val] m = j) ↔ (Even m.val ↔ Even j.val) := by
  constructor
  · rintro ⟨n,rfl⟩
    exact (rank_parity f n.val m).symm
  · intro hp
    obtain ⟨n,hn⟩ := (rank_orbits f m j).mp hp
    exact ⟨⟨n%f.q,Nat.mod_lt _ f.q_pos⟩,(rank_iterate_mod f m n).trans hn⟩

lemma ranked_turn_iterate {F : Type*} (f : Flux) (z : Fin (2*f.q) → ℝ → F)
    (hturn : ∀ m k, z m (k+2*Real.pi) = z (rankMonodromy f m) k)
    (n : ℕ) (m : Fin (2*f.q)) (k : ℝ) :
    z m (k+2*Real.pi*n) = z ((rankMonodromy f)^[n] m) k := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have he : k+2*Real.pi*(n+1) = (k+2*Real.pi*n)+2*Real.pi := by push_cast; ring
    rw [Nat.cast_add,Nat.cast_one,he,hturn,ih,Function.iterate_succ_apply]

/-- With the rank permutation identified, the exact return clause follows
from coprimality and distinct running roots, as in Proposition 7.1. -/
lemma ranked_return_iff {F G : Type*} (f : Flux)
    (z : Fin (2*f.q) → ℝ → F) (v : Fin (2*f.q) → ℝ → G)
    (hz : ∀ m k, z m (k+2*Real.pi) = z (rankMonodromy f m) k)
    (hv : ∀ m k, v m (k+2*Real.pi) = v (rankMonodromy f m) k)
    (hbase : Function.Injective (fun m => z m (Real.pi/2)))
    (m : Fin (2*f.q)) (n : ℕ) :
    (∀ k, z m (k+2*Real.pi*n) = z m k ∧ v m (k+2*Real.pi*n) = v m k) ↔ f.q ∣ n := by
  constructor
  · intro h
    apply (rank_returns f n m).mp
    apply hbase
    change z ((rankMonodromy f)^[n] m) (Real.pi/2) = z m (Real.pi/2)
    rw [← ranked_turn_iterate f z hz n m (Real.pi/2)]
    exact (h (Real.pi/2)).1
  · intro hn k
    rw [ranked_turn_iterate f z hz,ranked_turn_iterate f v hv,
      (rank_returns f n m).mpr hn]
    exact ⟨rfl,rfl⟩

/-- Split the integral along one q-turn circuit into its q branch contributions
on one momentum turn. This is the last integral assembly in Proposition 7.1. -/
lemma ranked_circuit_integral (f : Flux) (v : Fin (2*f.q) → ℝ → ℝ)
    (hc : ∀ m, Continuous (v m))
    (hturn : ∀ m k, v m (k+2*Real.pi) = v (rankMonodromy f m) k)
    (m : Fin (2*f.q)) :
    (∫ k in (0:ℝ)..(2*Real.pi*f.q), v m k) =
      ∫ k in (0:ℝ)..(2*Real.pi), ∑ n : Fin f.q, v ((rankMonodromy f)^[n.val] m) k := by
  have ha := intervalIntegral.sum_integral_adjacent_intervals
    (f := v m) (μ := volume) (a := fun n : ℕ => 2*Real.pi*n) (n := f.q)
    (fun k hk => (hc m).intervalIntegrable _ _)
  simp only [Nat.cast_zero,mul_zero] at ha
  rw [← ha,intervalIntegral.integral_finset_sum]
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro n hn
    have he := intervalIntegral.integral_comp_add_right (v m) (2*Real.pi*n.val)
      (a := (0:ℝ)) (b := 2*Real.pi)
    simp only [zero_add] at he
    have hend : 2*Real.pi+2*Real.pi*n.val = 2*Real.pi*((n.val+1:ℕ):ℝ) := by push_cast; ring
    rw [hend] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro k hk
    exact ranked_turn_iterate f v hturn n.val m k
  · intro n hn
    exact (hc _).intervalIntegrable _ _

end HarperSquare.ProveCircuit
