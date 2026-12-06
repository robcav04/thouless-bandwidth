import HarperSquare.Clock

/-! The algebraic steps in §7, between Propositions 7.2 and 7.3. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace HarperSquare.ProveFlow

/-- Negating u negates every cleared row, exactly as in §7. -/
theorem trace_neg_u (f : Flux) (u z : ℂ) :
    D f (-u) z = (-1:ℂ)^f.q * D f u z := by
  have hr (j : ℕ) : Frow f (-u) z (-1) j = -Frow f u z (-1) j := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Frow, rowOver] <;> ring
  have ho (A : ℕ → Mat₂ ℂ) (n : ℕ) :
      ordered (fun j => -A j) n = (-1:ℂ)^n • ordered A n := by
    induction n with
    | zero => simp [ordered]
    | succ n ih =>
      simp only [ordered, ih, Matrix.mul_smul, neg_mul, pow_succ]
      simp [mul_comm]
  simp only [D, transfer, funext hr, ho, Matrix.trace_smul, smul_eq_mul]

/-- Under z ↦ -z each diagonal step changes sign. An open path has an
even number of exchanges exactly when its endpoints agree. The induction
records this endpoint parity; taking the trace closes the paths (§7). -/
theorem trace_neg_z (f : Flux) (u z : ℂ) :
    D f u (-z) = (-1:ℂ)^f.q * D f u z := by
  have hpath (n : ℕ) (i j : Fin 2) :
      ordered (Frow f u (-z) (-1)) n i j =
        (-1:ℂ)^n * (if i = j then 1 else -1) * ordered (Frow f u z (-1)) n i j := by
    induction n generalizing i j with
    | zero =>
      fin_cases i <;> fin_cases j <;> simp [ordered]
    | succ n ih =>
      simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two, ih, pow_succ]
      fin_cases i <;> fin_cases j <;> simp [Frow, rowOver] <;> ring
  simp only [D, transfer, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    hpath, ite_true, mul_one]
  ring

/-- The explicit odd phase in §7: its square is -δ. The proof reduces the
integer exponent modulo q and uses uniqueness of a square among odd roots. -/
theorem odd_phase_square (f : Flux) (hq : Odd f.q) :
    zOdd f ^ 2 = -reciprocityPhase f := by
  let m := (f.q-1)/2
  have hqm : f.q = 2*m+1 := by
    obtain ⟨k, hk⟩ := hq
    dsimp [m]
    omega
  have hm : ((f.q-1)/2:ℤ) = (m:ℤ) := by
    dsimp [m]
    omega
  have hw : omega f ^ (f.q:ℤ) = 1 := by
    simpa using (omega_primitive f).pow_eq_one
  have hzq : zOdd f ^ f.q = 1 := by
    rw [zOdd, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, hw, _root_.one_zpow]
  have hs : (zOdd f ^ 2)^2 * omega f = 1 := by
    have he : (-((f.q-1)/2:ℤ)^2)*2*2 =
        (f.q:ℤ)*(2-(f.q:ℤ))-1 := by
      have hcast : (f.q:ℤ) = 2*(m:ℤ)+1 := by exact_mod_cast hqm
      rw [hm]
      rw [hcast]
      ring
    rw [show (zOdd f ^ 2)^2 = zOdd f ^ 4 by ring, zOdd,
      ← zpow_natCast, ← _root_.zpow_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (-((f.q-1)/2:ℤ)^2)*4 = (f.q:ℤ)*(2-(f.q:ℤ))-1 by linear_combination he,
      zpow_sub₀ (omega_ne_zero f), _root_.zpow_mul, hw]
    simp [omega_ne_zero f]
  have hsq : (zOdd f ^ 2)^2 = (-reciprocityPhase f)^2 := by
    apply mul_right_cancel₀ (omega_ne_zero f)
    simpa using hs.trans (StopProofs.reciprocity_square f).symm
  have ha : (-reciprocityPhase f)^f.q = 1 := by
    rw [neg_pow, hq.neg_one_pow, StopProofs.reciprocity_power]
    ring
  have hb : (zOdd f ^ 2)^f.q = 1 := by rw [← pow_mul, mul_comm 2, pow_mul, hzq]; simp
  have hb' : ((-reciprocityPhase f)^2)^m * (zOdd f^2) = 1 := by
    rw [← hsq, ← pow_mul, ← pow_succ, ← hqm, hb]
  have ha' : ((-reciprocityPhase f)^2)^m * (-reciprocityPhase f) = 1 := by
    rw [← pow_mul, ← pow_succ, ← hqm, ha]
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr
    (Complex.exp_ne_zero _)))) (hb'.trans ha'.symm)

theorem odd_phase_norm (f : Flux) : ‖zOdd f‖ = 1 := by
  simp [zOdd, norm_zpow, RowProofs.omega_norm_one]

end HarperSquare.ProveFlow


