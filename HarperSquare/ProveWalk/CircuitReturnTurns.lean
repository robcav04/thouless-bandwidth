import HarperSquare.ProveWalk.CircuitTurns
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Proposition 7.3 Step 2: a returning physical state
has an integral momentum winding. Proposition 7.1's exact rank
cycle then makes that winding a multiple of q. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma momentum_phase_eq_turn (k a : ℝ) (h : phase (-k) = phase (-a)) :
    ∃ n : ℤ, k = a+(n:ℝ)*(2*Real.pi) := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  refine ⟨-n,?_⟩
  push_cast
  linarith

lemma PhysicalCircuitData.natural_return_multiple {f : Flux} {x : ℝ}
    (C : PhysicalCircuitData f x) (m : Fin (2*f.q)) (n : ℕ) (a : ℝ)
    (ha : Real.sin a ≠ 0) (hreturn : C.z m (a+2*Real.pi*n) = C.z m a) :
    ∃ b : ℕ, n = f.q*b := C.turn_divides_of_return m n a ha hreturn

lemma PhysicalCircuitData.return_turn_multiple {f : Flux} {x : ℝ}
    (C : PhysicalCircuitData f x) (m : Fin (2*f.q)) (k a : ℝ)
    (ha : Real.sin a ≠ 0) (hphase : phase (-k) = phase (-a))
    (hz : C.z m k = C.z m a) :
    ∃ b : ℤ, k = a+(b:ℝ)*(2*Real.pi*f.q) := by
  obtain ⟨n,hn⟩ := momentum_phase_eq_turn k a hphase
  have hsin : Real.sin k = Real.sin a := by rw [hn,Real.sin_add_int_mul_two_pi]
  cases n with
  | ofNat n =>
    have he : k = a+2*Real.pi*n := by
      simp only [Int.ofNat_eq_natCast,Int.cast_natCast] at hn
      rw [hn]
      ring
    obtain ⟨b,hb⟩ := C.natural_return_multiple m n a ha (by rw [← he]; exact hz)
    refine ⟨b,?_⟩
    rw [he,hb]
    push_cast
    ring
  | negSucc n =>
    have he : a = k+2*Real.pi*(n+1:ℕ) := by
      simp only [Int.cast_negSucc] at hn
      push_cast at hn ⊢
      linarith
    obtain ⟨b,hb⟩ := C.natural_return_multiple m (n+1) k (by rw [hsin]; exact ha)
      (by rw [← he]; exact hz.symm)
    refine ⟨-(b:ℤ),?_⟩
    have he' : a = k+2*Real.pi*(f.q*b:ℕ) := by rw [hb] at he; exact he
    push_cast at he' ⊢
    linarith

end HarperSquare.ProveWalk
