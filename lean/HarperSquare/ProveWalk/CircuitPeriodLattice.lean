import HarperSquare.ProveWalk.CircuitFullPeriod
import HarperSquare.ProveWalk.CircuitReturnTurns
import HarperSquare.ProveWalk.OrbitPeriodMultiplier

/-! Proposition 7.3 Step 2: carry the physical circuit's
exact winding count to its complete elapsed-time orbit. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace HarperSquare.ProveWalk

lemma orbit_period_int_mul {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T : ℝ) (hper : Preprint.OrbitPeriod Γ T) (n : ℤ) :
    Preprint.OrbitPeriod Γ ((n:ℝ)*T) := by
  have h : Function.Periodic (fun t : ℂ => (Γ.u t,Γ.z t)) (T:ℂ) :=
    fun t => orbit_period_value Γ T hper t
  intro s
  filter_upwards [] with t
  simpa only [zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast] using h.zsmul n t

lemma circuit_return_time_multiple {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a))
    (T : ℝ) (hwT : Γ.w T = Γ.w 0) (hzT : Γ.z T = Γ.z 0) :
    ∃ n : ℤ, T = (n:ℝ)*(4*K x) := by
  let L : ℝ := 2*Real.pi*f.q
  let P : ℝ := ∫ k in (0:ℝ)..L, C.speed m k
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  obtain ⟨hzEq,hwEq⟩ := circuit_elapsed_coordinates C hx m a hka Γ hua hza hinit
  have hw0 : Γ.w 0 = phase (-a) := by
    simpa only [elapsedPrimitive,intervalIntegral.integral_same,Complex.ofReal_zero] using congrFun hwEq a
  have hz0 : Γ.z 0 = C.z m a := congrArg Prod.snd hinit
  obtain ⟨k,hkT⟩ := C.elapsed_surjective hx m a T
  have hwk : phase (-k) = phase (-a) := by
    rw [← congrFun hwEq k,hkT,hwT,hw0]
  have hzk : C.z m k = C.z m a := by
    rw [← congrFun hzEq k,hkT,hzT,hz0]
  obtain ⟨b,hb⟩ := C.return_turn_multiple m k a hka hwk hzk
  have hT : T = (b:ℝ)*P := by
    rw [← hkT,hb]
    exact elapsed_at_zsmul (C.speed m) hc L (C.full_turn_period m).2 a b
  have htime : |P| = 4*K x := C.period_time m
  rcases le_total 0 P with hp | hp
  · rw [abs_of_nonneg hp] at htime
    exact ⟨b,by rw [hT,htime]⟩
  · rw [abs_of_nonpos hp] at htime
    refine ⟨-b,?_⟩
    rw [hT,← htime]
    push_cast
    ring

lemma circuit_period_lattice {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) (T : ℝ) :
    Preprint.OrbitPeriod Γ T ↔ ∃ n : ℤ, T = (n:ℝ)*(4*K x) := by
  constructor
  · intro hper
    have hwT : Γ.w T = Γ.w 0 := by
      simpa only [zero_add] using orbit_period_multiplier Γ T hper 0
    have hzT : Γ.z T = Γ.z 0 := by
      simpa only [zero_add] using congrArg Prod.snd (orbit_period_value Γ T hper 0)
    exact circuit_return_time_multiple C hx m a hka Γ hua hza hinit T hwT hzT
  · rintro ⟨n,rfl⟩
    exact orbit_period_int_mul Γ _ (circuit_positive_period C hx m a hka Γ hua hza hinit) n

lemma circuit_least_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a))
    (T : ℝ) (hT : 0 < T) (hper : Preprint.OrbitPeriod Γ T) : 4*K x ≤ T := by
  obtain ⟨n,hn⟩ := (circuit_period_lattice C hx m a hka Γ hua hza hinit T).mp hper
  have hnpos : (0:ℝ) < n := (mul_pos_iff_of_pos_right (square_period_pos x hx)).mp (hn ▸ hT)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast hnpos : (0:ℤ) < n))
  rw [hn]
  nlinarith [square_period_pos x hx]

end HarperSquare.ProveWalk
