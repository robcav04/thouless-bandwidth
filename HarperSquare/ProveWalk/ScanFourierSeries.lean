import HarperSquare.Clock
import HarperSquare.StopProofs.ClockFourier
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Proposition 7.3 Step 3: reconstruct the real even
scan from its Fourier coefficients. This elementary analytic Fourier
inversion is the comparison used after termwise Poisson integration. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma clock_coeff_shift (F : ℝ → ℂ) (hp : Function.Periodic F (2*Real.pi)) (k : ℝ) (n : ℤ) :
    StopProofs.clockCoeff (fun r => F (r+k)) n = phase ((n:ℝ)*k)*StopProofs.clockCoeff F n := by
  let G : ℝ → ℂ := fun r => phase (-(n:ℝ)*r)*F r
  have hGp : Function.Periodic G (2*Real.pi) := by
    intro r
    dsimp [G]
    rw [show -(n:ℝ)*(r+2*Real.pi) = -(n:ℝ)*r+(-(n:ℝ)*(2*Real.pi)) by ring,
      RowProofs.phase_add,StopProofs.clock_wave_turn,mul_one,hp]
  have he (r : ℝ) : phase (-(n:ℝ)*r)*F (r+k) = phase ((n:ℝ)*k)*G (r+k) := by
    dsimp [G]
    rw [← mul_assoc,← RowProofs.phase_add]
    congr 2
    ring
  unfold StopProofs.clockCoeff
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right]
  have hi : (∫ r in k..2*Real.pi+k, G r) = ∫ r in (0:ℝ)..2*Real.pi, G r := by
    simpa only [zero_add,add_comm (2*Real.pi)] using hGp.intervalIntegral_add_eq k 0
  rw [zero_add,hi]
  ring

lemma real_even_fourier_series (F : ℝ → ℝ) (ha : ∀ r, AnalyticAt ℝ F r)
    (hp : Function.Periodic F (2*Real.pi)) (heven : ∀ r, F (-r) = F r) (k : ℝ) :
    HasSum (fun n : ℕ => 2*(phase (((n+1:ℕ):ℝ)*k)*
      StopProofs.clockCoeff (fun r => (F r:ℂ)) ((n+1:ℕ):ℤ)).re)
      (F k-(StopProofs.clockCoeff (fun r => (F r:ℂ)) 0).re) := by
  let FC : ℝ → ℂ := fun r => (F r:ℂ)
  have hFC : ∀ r, AnalyticAt ℝ FC r := fun r =>
    (Complex.ofRealCLM.analyticAt (F r)).comp (ha r)
  have hpC : Function.Periodic FC (2*Real.pi) := fun r => congrArg Complex.ofReal (hp r)
  have heC : ∀ r, FC (-r) = FC r := fun r => congrArg Complex.ofReal (heven r)
  have hshift : ∀ r, AnalyticAt ℝ (fun r => FC (r+k)) r := by
    intro r
    exact AnalyticAt.comp (f := fun t : ℝ => t+k) (g := FC) (x := r)
      (hFC (r+k)) (analyticAt_id.add analyticAt_const)
  have hpShift : Function.Periodic (fun r => FC (r+k)) (2*Real.pi) := by
    intro r
    change FC ((r+2*Real.pi)+k) = FC (r+k)
    rw [show r+2*Real.pi+k = (r+k)+2*Real.pi by ring,hpC]
  let A : ℤ → ℂ := fun j => phase ((j:ℝ)*k)*StopProofs.clockCoeff FC j
  have hs : HasSum A (F k:ℂ) := by
    have hInv := StopProofs.clock_coeff_inversion (fun r => FC (r+k)) hshift hpShift
    have hsum := (StopProofs.clock_coeff_summable (fun r => FC (r+k)) hshift hpShift).hasSum
    rw [hInv] at hsum
    have hsum' : HasSum (StopProofs.clockCoeff (fun r => FC (r+k))) (F k:ℂ) := by
      simpa only [zero_add,FC] using hsum
    exact hsum'.congr_fun (fun j => (clock_coeff_shift FC hpC k j).symm)
  have htail := (hasSum_nat_add_iff' 1).mpr hs.nat_add_neg
  have htReal := Complex.reCLM.hasSum htail
  have hzero : A 0 = StopProofs.clockCoeff FC 0 := by simp [A,phase]
  have hpair (j : ℤ) : (A j+A (-j)).re = 2*(phase ((j:ℝ)*k)*StopProofs.clockCoeff FC j).re := by
    have hr := StopProofs.clock_coeff_real F hp heven j
    have hc := StopProofs.clock_coeff_even FC hpC heC j
    have hphase (a : ℝ) : phase (-a) = conj (phase a) := by simp [phase,← Complex.exp_conj]
    simp only [A]
    rw [hc]
    simp only [Int.cast_neg,neg_mul,hphase,Complex.add_re,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,FC] at *
    rw [hr]
    ring
  have hterm (n : ℕ) : (A ((n+1:ℕ):ℤ)+A (-((n+1:ℕ):ℤ))).re =
      2*(phase (((n+1:ℕ):ℝ)*k)*StopProofs.clockCoeff FC ((n+1:ℕ):ℤ)).re := by
    simpa only [Int.cast_natCast] using hpair ((n+1:ℕ):ℤ)
  convert htReal.congr_fun (fun n => (hterm n).symm) using 1
  simp only [Finset.sum_range_one,Nat.cast_zero,neg_zero,Complex.reCLM_apply,hzero,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re]
  ring

end HarperSquare.ProveWalk
