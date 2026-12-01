import HarperSquare.LayerProofs.Exchanges

noncomputable section
namespace HarperSquare.LayerProofs

theorem open_exchange_odd {F : Type*} [Field F] [CharZero F] (ω ι z : F) (m : ℕ)
    (hω : IsPrimitiveRoot ω (2*m+1)) (hι : ι^2 = -1) :
    openOver ω ι z (2*m+1) =
      !![ω^(-(m:ℤ)^2), 0; 0, (ω^(-(m:ℤ)^2))⁻¹] := by
  have hω₀ : ω ≠ 0 := hω.ne_zero (by omega)
  rw [open_exchange ω ι z (2*m+1) (by omega) hω hι,
    show 2*m+1-1 = 2*m by omega, core_even ω ι hω₀ hι]
  have he : ω^(-(m:ℤ)*((m:ℤ)+1)) = (ω^(-(m:ℤ)^2))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← zpow_add₀ hω₀,
      show -(m:ℤ)*((m:ℤ)+1) + -(m:ℤ)^2 = ((2*m+1:ℕ):ℤ)*(-(m:ℤ)) by
        push_cast; ring,
      zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
  rw [he]

theorem open_exchange_even {F : Type*} [Field F] [CharZero F] (ω ι z : F) (m : ℕ)
    (hω : IsPrimitiveRoot ω (2*m+2)) (hι : ι^2 = -1) :
    openOver ω ι z (2*m+2) = !![0, ι^(2*m+1); ι^(2*m+1), 0] := by
  have hω₀ : ω ≠ 0 := hω.ne_zero (by omega)
  have hh : IsPrimitiveRoot (ω^(m+1)) 2 :=
    hω.pow (by omega) (by ring)
  have hh' : ω^((m:ℤ)+1) = -1 := by
    rw [← Nat.cast_add_one, zpow_natCast]
    exact hh.eq_neg_one_of_two_right
  have hp (n : ℕ) : ω^(-((m:ℤ)+1)*(n:ℤ)) = (-1:F)^n := by
    rw [show -((m:ℤ)+1)*(n:ℤ) = ((m:ℤ)+1)*(-(n:ℤ)) by ring,
      zpow_mul, hh', zpow_neg, zpow_natCast]
    rw [← inv_pow, inv_neg, inv_one]
  have he₁ : ω^(-(m:ℤ)*((m:ℤ)+1)) = (-1:F)^m := by
    rw [show -(m:ℤ)*((m:ℤ)+1) = -((m:ℤ)+1)*(m:ℤ) by ring, hp m]
  have he₂ : ω^(-((m:ℤ)+1)^2) = (-1:F)^(m+1) := by
    rw [show -((m:ℤ)+1)^2 = -((m:ℤ)+1)*((m+1:ℕ):ℤ) by push_cast; ring, hp (m+1)]
  rw [open_exchange ω ι z (2*m+2) (by omega) hω hι,
    show 2*m+2-1 = 2*m+1 by omega, core_odd ω ι hω₀ hι, he₁, he₂]
  have hb : ι^(2*m+1) = ι*(-1:F)^m := by
    rw [pow_add, pow_mul, hι, pow_one]
    ring
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hb, pow_succ] <;> ring

theorem O_at_I_odd (f : Flux) (hq : Odd f.q) (z : ℂ) :
    O f Complex.I z = !![zOdd f, 0; 0, (zOdd f)⁻¹] := by
  rcases hq with ⟨m,hm⟩
  have hq' : f.q = 2*m+1 := by omega
  have hm' : ((f.q-1)/2:ℤ) = (m:ℤ) := by omega
  have hz : zOdd f = omega f^(-(m:ℤ)^2) := by simp only [zOdd, hm']
  change openOver (omega f) Complex.I z f.q = _
  rw [hq', open_exchange_odd (omega f) Complex.I z m
    (by simpa [hq'] using omega_primitive f) Complex.I_sq, hz]

theorem O_at_I_even (f : Flux) (hq : Even f.q) (z : ℂ) :
    O f Complex.I z = !![0, beta f; beta f, 0] := by
  rcases hq with ⟨n,hn⟩
  have hn₀ : n ≠ 0 := by intro h; have := f.q_pos; omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hq' : f.q = 2*m+2 := by omega
  change openOver (omega f) Complex.I z f.q = _
  rw [hq', open_exchange_even (omega f) Complex.I z m
    (by simpa [hq'] using omega_primitive f) Complex.I_sq]
  simp only [beta, hq', show 2*m+2-1 = 2*m+1 by omega]

end HarperSquare.LayerProofs
