import HarperSquare.ProveWalk.PhysicalCircuitsGiven

/-! Proposition 7.3 Step 2: retain the exact q-turn
condition from Proposition 7.1 when a complete orbit returns to a
physical state. Root injectivity identifies its returning rank. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma momentum_phase_add_turn (k : ℝ) (n : ℕ) :
    phase (-(k+2*Real.pi*n)) = phase (-k) := by
  simp only [RowProofs.phase_neg,RowProofs.phase_add,RowProofs.phase_two_pi_nat,mul_one]

lemma PhysicalCircuitData.turn_iterate {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (n : ℕ) (k : ℝ) :
    C.z m (k+2*Real.pi*n) = C.z ((Preprint.rankMonodromy f)^[n] m) k ∧
      C.speed m (k+2*Real.pi*n) = C.speed ((Preprint.rankMonodromy f)^[n] m) k := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have he : k+2*Real.pi*(n+1:ℕ) = (k+2*Real.pi*n)+2*Real.pi := by push_cast; ring
    rw [he,(C.turn m (k+2*Real.pi*n)).1,(C.turn m (k+2*Real.pi*n)).2,
      Function.iterate_succ_apply]
    exact ih (Preprint.rankMonodromy f m)

lemma PhysicalCircuitData.turn_divides_of_return {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (n : ℕ) (k : ℝ) (hk : Real.sin k ≠ 0)
    (hreturn : C.z m (k+2*Real.pi*n) = C.z m k) : f.q ∣ n := by
  have he := (C.turn_iterate m n k).1
  have hstate : C.z m k = C.z ((Preprint.rankMonodromy f)^[n] m) k := hreturn.symm.trans he
  have hrank : (Preprint.rankMonodromy f)^[n] m = m := ((C.running k hk).1 hstate).symm
  apply (C.turn_period m n).mp
  intro s
  simpa only [hrank] using C.turn_iterate m n s

lemma PhysicalCircuitData.full_turn_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) :
    Function.Periodic (C.z m) (2*Real.pi*f.q) ∧ Function.Periodic (C.speed m) (2*Real.pi*f.q) := by
  have h := (C.turn_period m f.q).mpr (dvd_refl f.q)
  exact ⟨fun k => (h k).1,fun k => (h k).2⟩

end HarperSquare.ProveWalk
