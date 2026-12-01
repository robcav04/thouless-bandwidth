import HarperSquare.ProveWalk.CircuitFullPeriod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Proposition 7.3 Step 3: use the actual positive
elapsed-time integral to reparametrize one complete physical circuit.
The start of its q-turn momentum interval does not affect the integral. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma circuit_elapsed_power_integral {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (hp : ∀ k, 0 < C.speed m k) (Γ : Preprint.CompleteLevelOrbit f x)
    (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) (n : ℕ) :
    (∫ v in (0:ℝ)..(4*K x), Γ.w v^n) =
      ∫ k in (0:ℝ)..(2*Real.pi*f.q), phase (-k)^n*(C.speed m k:ℂ) := by
  let L : ℝ := 2*Real.pi*f.q
  let τ := elapsedPrimitive (C.speed m) a
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hPnonneg : 0 ≤ ∫ k in (0:ℝ)..L, C.speed m k :=
    intervalIntegral.integral_nonneg hL (fun k hk => (hp k).le)
  have hP : (∫ k in (0:ℝ)..L, C.speed m k) = 4*K x := by
    have ht : |∫ k in (0:ℝ)..L, C.speed m k| = 4*K x := C.period_time m
    simpa only [abs_of_nonneg hPnonneg] using ht
  have hτ0 : τ a = 0 := by simp [τ,elapsedPrimitive]
  have hτL : τ (a+L) = 4*K x := by
    have ht := elapsed_at_zsmul (C.speed m) hc L (C.full_turn_period m).2 a (1:ℤ)
    simpa only [Int.cast_one,one_mul,hP] using ht
  obtain ⟨hzEq,hwEq⟩ := circuit_elapsed_coordinates C hx m a hka Γ hua hza hinit
  have hcw : Continuous (fun v : ℝ => Γ.w (v:ℂ)^n) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have ha := (circuit_real_physical C hx m a hka Γ hua hza hinit v).2.2.1
    exact ((ha.continuousAt.comp Complex.continuous_ofReal.continuousAt).pow n)
  have hchange := intervalIntegral.integral_deriv_smul_comp
    (f := τ) (f' := C.speed m) (g := fun v : ℝ => Γ.w (v:ℂ)^n)
    (a := a) (b := a+L) (fun k hk => elapsed_primitive_derivative (C.speed m) hc a k)
    hc.continuousOn hcw
  have hcoord (k : ℝ) : Γ.w (τ k:ℂ) = phase (-k) := congrFun hwEq k
  simp only [Function.comp_def,hcoord,hτ0,hτL,Complex.real_smul] at hchange
  let F : ℝ → ℂ := fun k => phase (-k)^n*(C.speed m k:ℂ)
  have hFp : Function.Periodic F L := by
    intro k
    dsimp [F,L]
    rw [momentum_phase_add_turn,(C.full_turn_period m).2 k]
  have hperiod : (∫ k in a..a+L, F k) = ∫ k in (0:ℝ)..L, F k := by
    simpa only [zero_add] using hFp.intervalIntegral_add_eq a 0
  rw [← hperiod]
  simpa only [F,mul_comm] using hchange.symm

end HarperSquare.ProveWalk
