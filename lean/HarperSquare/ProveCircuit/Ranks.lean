import HarperSquare.PreprintFlow
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- Proposition 7.1: composing the two cluster reversals shifts the rank
by -2m₀; the zero-sum phase calculation gives m₀ ≡ -p (mod q). -/
lemma two_rank_reversals (m m₀ q : ℤ) :
    (q-1-(2*m₀+q-1-m)) = m-2*m₀ := by ring

/-- Proposition 7.1: n turns translate cyclic ranks by 2pn. -/
lemma rank_iterate (f : Flux) (n : ℕ) (m : Fin (2*f.q)) :
    ((rankMonodromy f)^[n] m).val = (m.val+2*f.p*n)%(2*f.q) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt m.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', rankMonodromy, Fin.val_mk, ih]
    rw [Nat.mod_add_mod]
    congr 1
    ring

/-- The coprimality step in Proposition 7.1: each cyclic rank has exactly
q turns as its least positive return, including the reduced flux 0/1. -/
lemma rank_returns (f : Flux) (n : ℕ) (m : Fin (2*f.q)) :
    (rankMonodromy f)^[n] m = m ↔ f.q ∣ n := by
  rw [Fin.ext_iff, rank_iterate]
  have hm : m.val%(2*f.q) = m.val := Nat.mod_eq_of_lt m.isLt
  constructor
  · intro h
    have he : Nat.ModEq (2*f.q) (m.val+2*f.p*n) (m.val+0) := by
      simpa only [Nat.ModEq, Nat.add_zero, hm] using h
    have he0 := he.add_left_cancel' m.val
    have hd : 2*f.q ∣ 2*(f.p*n) := by
      simpa only [Nat.mul_assoc] using Nat.modEq_zero_iff_dvd.mp he0
    have hd' : f.q ∣ f.p*n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    exact f.reduced.symm.dvd_mul_left.mp hd'
  · intro hn
    have hd : 2*f.q ∣ 2*f.p*n := by
      obtain ⟨a,rfl⟩ := hn
      exact ⟨f.p*a, by ring⟩
    have he := (Nat.modEq_zero_iff_dvd.mpr hd).add_left m.val
    simpa only [Nat.ModEq, Nat.add_zero, hm] using he

/-- The shift by 2p preserves the two parity classes of cyclic ranks. -/
lemma rank_parity (f : Flux) (n : ℕ) (m : Fin (2*f.q)) :
    Even ((rankMonodromy f)^[n] m).val ↔ Even m.val := by
  rw [rank_iterate, Nat.even_iff, Nat.even_iff]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 f.q)]
  simp [Nat.add_mod, Nat.mul_mod]

/-- Proposition 7.1: coprimality makes each parity class a single orbit.
Together with `rank_returns`, these are precisely the two q-turn circuits
at the level of the rank permutation. -/
lemma rank_orbits (f : Flux) (m n : Fin (2*f.q)) :
    (Even m.val ↔ Even n.val) ↔ ∃ a : ℕ, (rankMonodromy f)^[a] m = n := by
  constructor
  · intro hpar
    haveI : NeZero f.q := ⟨Nat.ne_of_gt f.q_pos⟩
    let P : (ZMod f.q)ˣ := ZMod.unitOfCoprime f.p f.reduced
    let c : ZMod f.q := (↑P⁻¹)*(((n.val/2 : ℕ) : ZMod f.q)-((m.val/2 : ℕ) : ZMod f.q))
    let a : ℕ := c.val
    have hsolve : (f.p : ZMod f.q)*(a : ZMod f.q)+((m.val/2 : ℕ) : ZMod f.q) = ((n.val/2 : ℕ) : ZMod f.q) := by
      have hc : (a : ZMod f.q) = c := ZMod.natCast_zmod_val c
      rw [hc]
      change (P : ZMod f.q) * ((↑P⁻¹)*(((n.val/2 : ℕ) : ZMod f.q)-((m.val/2 : ℕ) : ZMod f.q))) +
        ((m.val/2 : ℕ) : ZMod f.q) = ((n.val/2 : ℕ) : ZMod f.q)
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    have he : Nat.ModEq f.q (f.p*a+m.val/2) (n.val/2) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_add, Nat.cast_mul] using hsolve
    have hp2 : m.val%2 = n.val%2 := by
      rw [Nat.even_iff, Nat.even_iff] at hpar
      have hm := Nat.mod_lt m.val (by decide : 0 < 2)
      have hn := Nat.mod_lt n.val (by decide : 0 < 2)
      omega
    have he2 := (he.mul_left' 2).add_right (m.val%2)
    have hm := Nat.mod_add_div m.val 2
    have hn := Nat.mod_add_div n.val 2
    have he' : Nat.ModEq (2*f.q) (m.val+2*f.p*a) n.val := by
      rw [Nat.mul_assoc]
      convert he2 using 1 <;> omega
    refine ⟨a, Fin.ext ?_⟩
    rw [rank_iterate]
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt n.isLt] using he'
  · rintro ⟨a,rfl⟩
    exact (rank_parity f a m).symm

end HarperSquare.ProveCircuit




