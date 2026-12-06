import HarperSquare.ProveResults.RateLevel

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma rate_floor_power (f : Flux) (N : ℕ)
    (hN : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊) :
    (160*Lambda f)^(2*N) ≤ (f.q:ℝ) := by
  have hL := Lambda_one_le f
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hq1 : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have hb : 1 < 160*Lambda f := by linarith
  have hlog : 0 < Real.log (160*Lambda f) := Real.log_pos hb
  have hn : (N:ℝ) ≤ Real.log f.q/(2*Real.log (160*Lambda f)) :=
    (Nat.cast_le.mpr hN).trans (Nat.floor_le (by positivity))
  have hm := (le_div_iff₀ (by positivity : 0 < 2*Real.log (160*Lambda f))).mp hn
  apply (Real.log_le_log_iff (by positivity) hq).mp
  rw [Real.log_pow]
  push_cast
  nlinarith

lemma rate_exponential_negligible (N : ℕ) (hN : 1 ≤ N) :
    (N:ℝ)/(160:ℝ)^N ≤ (N:ℝ)⁻¹^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast (show N < 2^N from Nat.lt_two_pow_self).le
  have hp : (N:ℝ)^3 ≤ (160:ℝ)^N := by
    calc
      _ ≤ ((2:ℝ)^N)^3 := by gcongr
      _ = (8:ℝ)^N := by rw [← pow_mul, mul_comm N 3, pow_mul]; norm_num
      _ ≤ _ := by gcongr; norm_num
  rw [inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (160:ℝ)^N) (sq_pos_of_pos hn)).mpr
  nlinarith

end HarperSquare.ProveResults
