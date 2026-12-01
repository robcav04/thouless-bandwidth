import HarperSquare.ProveWalk.OrbitReturns
import HarperSquare.ProveWalk.CircuitPhysicalReal
import HarperSquare.ProveWalk.CircuitTurns

/-! Proposition 7.3 Step 2: the signed physical-circuit
increment is a period of the complete orbit. Reversing its orientation
therefore supplies the positive period 4K(x). -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace HarperSquare.ProveWalk

lemma orbit_period_neg {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T : ℝ) (hper : Preprint.OrbitPeriod Γ T) : Preprint.OrbitPeriod Γ (-T) := by
  intro s
  filter_upwards [] with t
  have h := orbit_period_value Γ T hper (t-T)
  have he : t-(T:ℂ)+(T:ℂ) = t := sub_add_cancel t T
  rw [he] at h
  simpa only [Complex.ofReal_neg,sub_eq_add_neg] using h.symm

lemma circuit_signed_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    Preprint.OrbitPeriod Γ (∫ k in (0:ℝ)..(2*Real.pi*f.q), C.speed m k) := by
  let L : ℝ := 2*Real.pi*f.q
  let P : ℝ := ∫ k in (0:ℝ)..L, C.speed m k
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  obtain ⟨hzEq,hwEq⟩ := circuit_elapsed_coordinates C hx m a hka Γ hua hza hinit
  have hτ : elapsedPrimitive (C.speed m) a (a+L) = P := by
    simpa only [Int.cast_one,one_mul] using
      elapsed_at_zsmul (C.speed m) hc L (C.full_turn_period m).2 a (1:ℤ)
  have hzP : Γ.z P = Γ.z 0 := by
    have h := congrFun hzEq (a+L)
    rw [hτ,(C.full_turn_period m).1 a] at h
    exact h.trans (congrArg Prod.snd hinit).symm
  have hwP : Γ.w P = Γ.w 0 := by
    have h := congrFun hwEq (a+L)
    rw [hτ,momentum_phase_add_turn a f.q] at h
    have h0 : Γ.w 0 = phase (-a) := by
      simpa only [elapsedPrimitive,intervalIntegral.integral_same,Complex.ofReal_zero] using congrFun hwEq a
    exact h.trans h0.symm
  have hphys := circuit_real_physical C hx m a hka Γ hua hza hinit
  have hw01 : Γ.w 0 ≠ 1 := by
    have h0 : Γ.w 0 = phase (-a) := by
      simpa only [elapsedPrimitive,intervalIntegral.integral_same,Complex.ofReal_zero] using congrFun hwEq a
    rw [h0]
    exact (LayerProofs.phase_running_nonstops a hka).1
  have huP : Γ.u P = Γ.u 0 := by
    rw [(orbit_control_at Γ P (hphys P).2.2.1 (by rw [hwP]; exact hw01)).2,
      hwP,← (orbit_control_at Γ 0 (hphys 0).2.2.1 hw01).2]
  have hu0 : Γ.u 0 ≠ 0 := by
    have hU : Γ.u 0 = (rapidity a:ℂ) := congrArg Prod.fst hinit
    rw [hU]
    exact (RowProofs.rapidity_controls a hka).1
  have hz0 : Γ.z 0 ≠ 0 := by
    have h : ‖Γ.z 0‖ = 1 := by simpa only [Complex.ofReal_zero] using (hphys 0).2.1
    intro he
    rw [he,norm_zero] at h
    norm_num at h
  exact orbit_period_of_affine_return Γ hu0 hz0 hua hza P (Prod.ext huP hzP)

lemma circuit_positive_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    Preprint.OrbitPeriod Γ (4*K x) := by
  have hp := circuit_signed_period C hx m a hka Γ hua hza hinit
  have htime := C.period_time m
  rcases le_total 0 (∫ k in (0:ℝ)..(2*Real.pi*f.q), C.speed m k) with h | h
  · rw [abs_of_nonneg h] at htime
    simpa only [htime] using hp
  · have hn := orbit_period_neg Γ _ hp
    rw [abs_of_nonpos h] at htime
    simpa only [htime] using hn

end HarperSquare.ProveWalk
