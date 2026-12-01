import HarperSquare.BandLaw

noncomputable section
open Filter
open scoped Topology
namespace HarperSquare.ProveResults

/-- Proposition 9.1, end of Step 5: the floor in N loses at most a factor two. -/
lemma rate_floor_scale (L : ℝ) (hL : 320 ≤ L) (hlog : 1 ≤ Real.log L)
    (hsmall : 16 * Real.log L ≤ L) :
    let N := ⌊L / (2 * Real.log (160 * (1+L)))⌋₊
    2 ≤ N ∧ Real.log (Real.exp 1 * N) / (N : ℝ)^2 ≤
      128 * (Real.log L)^3 / L^2 := by
  let A := Real.log (160 * (1+L))
  have hLp : 0 < L := by linarith
  have hlogp : 0 < Real.log L := by linarith
  have hAlo : Real.log L ≤ A := by
    apply Real.log_le_log hLp
    nlinarith
  have hAhi : A ≤ 2 * Real.log L := by
    calc
      A ≤ Real.log (L^2) := Real.log_le_log (by positivity) (by
        have hh := mul_nonneg hLp.le (show 0 ≤ L-320 by linarith)
        nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hAp : 0 < A := lt_of_lt_of_le hlogp hAlo
  let N := ⌊L/(2*A)⌋₊
  have hX : 0 ≤ L/(2*A) := by positivity
  have hN : 2 ≤ N := by
    apply (Nat.le_floor_iff hX).mpr
    rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  have hNupper : (N : ℝ) ≤ L := by
    have hh := Nat.floor_le hX
    change (N : ℝ) ≤ L/(2*A) at hh
    have hXA : L/(2*A) ≤ L := (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right hLp.le (by linarith))
    exact hh.trans hXA
  have hNlower : L ≤ 8 * Real.log L * N := by
    have hh := Nat.lt_floor_add_one (L/(2*A))
    change L/(2*A) < (N : ℝ)+1 at hh
    have hh' := (div_lt_iff₀ (by positivity : 0 < 2*A)).mp hh
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hN)
    have hprod : 2*A*((N : ℝ)+1) ≤ 8*Real.log L*N := by
      calc
        _ ≤ 2*A*(2*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2*(2*Real.log L)*(2*N) := by gcongr
        _ = _ := by ring
    exact hh'.le.trans (by simpa only [mul_comm] using hprod)
  have hnum : Real.log (Real.exp 1 * N) ≤ 2 * Real.log L := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hNp.ne', Real.log_exp]
    have hh := Real.log_le_log hNp hNupper
    linarith
  refine ⟨hN, ?_⟩
  change Real.log (Real.exp 1 * N) / (N : ℝ)^2 ≤ _
  apply (div_le_div_iff₀ (sq_pos_of_pos hNp) (sq_pos_of_pos hLp)).mpr
  calc
    Real.log (Real.exp 1 * N) * L^2 ≤ (2*Real.log L)*L^2 :=
      mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (2*Real.log L)*(8*Real.log L*N)^2 := by gcongr
    _ = (128*(Real.log L)^3)*(N : ℝ)^2 := by ring

lemma eventual_rate_floor_scale :
    ∀ᶠ q : ℕ in atTop,
      let L := Real.log q
      let N := ⌊L / (2 * Real.log (160 * (1+L)))⌋₊
      2 ≤ N ∧ Real.log (Real.exp 1 * N) / (N : ℝ)^2 ≤
        128 * (Real.log L)^3 / L^2 := by
  have hsmall : ∀ᶠ L : ℝ in atTop, 16 * Real.log L ≤ L := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/16 by norm_num),
      eventually_ge_atTop (0 : ℝ)] with L h hL
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hL] at h
    have := (le_abs_self (Real.log L)).trans h
    linarith
  have hreal : ∀ᶠ L : ℝ in atTop,
      320 ≤ L ∧ 1 ≤ Real.log L ∧ 16 * Real.log L ≤ L :=
    (eventually_ge_atTop 320).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and hsmall)
  have hq := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop)).eventually hreal
  filter_upwards [hq] with q hq
  exact rate_floor_scale (Real.log q) hq.1 hq.2.1 hq.2.2

end HarperSquare.ProveResults
