import HarperSquare.Clock

/-! The odd reflection phase in §7, paragraph preceding (7.2). -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.ProveWalk
theorem odd_reflection_phase (f : Flux) (hq : Odd f.q) :
    zOdd f^f.q = 1 ∧ zOdd f^2 = -reciprocityPhase f ∧
    ∀ z : ℂ, z^f.q = 1 → z^2 = -reciprocityPhase f → z = zOdd f := by
  -- §7, paragraph defining z_odd: squaring is injective on odd-order roots.
  have hinj (a b : ℂ) (ha : a^f.q = 1) (hb : b^f.q = 1)
      (hsq : a^2 = b^2) : a = b := by
    obtain ⟨k, hk⟩ := hq
    have hqk : f.q = 2*k+1 := by omega
    have ha0 : a ≠ 0 := by
      intro hz
      simp [hz, Nat.ne_of_gt f.q_pos] at ha
    have hcommon : (a^2)^k*a = (a^2)^k*b := by
      calc
        (a^2)^k*a = a^f.q := by simp only [hqk, pow_mul, pow_succ]
        _ = 1 := ha
        _ = b^f.q := hb.symm
        _ = (a^2)^k*b := by simp only [hsq, hqk, pow_mul, pow_succ]
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 ha0)) hcommon
  -- The explicit formula omega^(-j_*²) is a q-th root of unity.
  let m : ℤ := ((f.q-1)/2 : ℤ)
  have hm : 2*m = (f.q:ℤ)-1 := by
    obtain ⟨k, hk⟩ := hq
    dsimp [m]
    omega
  have hzq : zOdd f^f.q = 1 := by
    change (omega f^(-m^2))^f.q = 1
    rw [← zpow_natCast, ← zpow_mul]
    apply ((omega_primitive f).zpow_eq_one_iff_dvd _).mpr
    exact ⟨-m^2, by ring⟩
  -- Its fourth power is omega^(-1), as is (-delta)^2.
  have hfour : zOdd f^4*omega f = 1 := by
    calc
      zOdd f^4*omega f = omega f^(-m^2*4+1) := by
        rw [zpow_add₀ (omega_ne_zero f), zpow_one, zpow_mul]
        rfl
      _ = 1 := by
        apply ((omega_primitive f).zpow_eq_one_iff_dvd _).mpr
        refine ⟨2-(f.q:ℤ), ?_⟩
        nlinarith [congrArg (fun a : ℤ => a^2) hm]
  have hdq : (-reciprocityPhase f)^f.q = 1 := by
    rw [neg_pow, hq.neg_one_pow, StopProofs.reciprocity_power]
    norm_num
  have hz2q : (zOdd f^2)^f.q = 1 := by
    rw [← pow_mul, mul_comm 2 f.q, pow_mul, hzq, one_pow]
  have heq : (zOdd f^2)^2 = (-reciprocityPhase f)^2 := by
    apply mul_right_cancel₀ (omega_ne_zero f)
    rw [← pow_mul, show 2*2=4 from rfl, hfour, neg_sq,
      StopProofs.reciprocity_square]
  have hz2 := hinj (zOdd f^2) (-reciprocityPhase f) hz2q hdq heq
  refine ⟨hzq, hz2, ?_⟩
  intro z hz hsq
  exact hinj z (zOdd f) hz hzq (hsq.trans hz2.symm)

end HarperSquare.ProveWalk

