import HarperSquare.ProveWalk.CircuitElapsedGlobal
import HarperSquare.ProveWalk.ElapsedPeriodicity

/-! Proposition 7.3 Step 2: the matched complete orbit
traces its entire physical real-time circuit. The nonzero circuit
increment makes its actual elapsed-time integral cover all real time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma square_period_pos (x : ℝ) (hx : |x| < 1) : 0 < 4*K x := by
  have hM := reference_positive x (abs_lt.mp hx)
  change 0 < (2/Real.pi)*K x at hM
  have hc : 0 < 2/Real.pi := div_pos (by norm_num) Real.pi_pos
  have hK : 0 < K x := by
    by_contra h
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)) hM
  linarith

lemma PhysicalCircuitData.elapsed_surjective {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) :
    Function.Surjective (elapsedPrimitive (C.speed m) a) := by
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  have hturn := (C.turn_period m f.q).mpr (dvd_refl f.q)
  have hper : Function.Periodic (C.speed m) (2*Real.pi*f.q) := fun k => (hturn k).2
  have hP : (∫ k in (0:ℝ)..(2*Real.pi*f.q), C.speed m k) ≠ 0 := by
    intro hz
    have h := C.period_time m
    rw [hz,abs_zero] at h
    exact (ne_of_gt (square_period_pos x hx)) h.symm
  exact elapsed_periodic_surjective (C.speed m) hc _ hper hP a

lemma circuit_real_physical {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    ∀ v : ℝ, ‖Γ.w v‖ = 1 ∧ ‖Γ.z v‖ = 1 ∧ AnalyticAt ℂ Γ.w v ∧ AnalyticAt ℂ Γ.z v := by
  obtain ⟨hzEq,hwEq⟩ := circuit_elapsed_coordinates C hx m a hka Γ hua hza hinit
  intro v
  obtain ⟨k,hk⟩ := C.elapsed_surjective hx m a v
  have hw : ‖Γ.w v‖ = 1 := by
    rw [← hk,congrFun hwEq k]
    simp [phase,Complex.norm_exp]
  have hz : ‖Γ.z v‖ = 1 := by
    rw [← hk,congrFun hzEq k]
    exact (C.charts m k).2.2.1
  have hwn : Γ.w v ≠ 0 := by intro he; rw [he,norm_zero] at hw; norm_num at hw
  have hzn : Γ.z v ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  exact ⟨hw,hz,
    meromorphic_nf_analytic_of_ne_zero Γ.w v (Γ.w_meromorphic (mem_univ _)) hwn,
    meromorphic_nf_analytic_of_ne_zero Γ.z v (Γ.z_meromorphic (mem_univ _)) hzn⟩

lemma orbit_control_at {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) (s : ℂ)
    (hwa : AnalyticAt ℂ Γ.w s) (hw1 : Γ.w s ≠ 1) :
    AnalyticAt ℂ Γ.u s ∧ Γ.u s = control (Γ.w s) := by
  have hden : 1-Γ.w s ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hca : AnalyticAt ℂ (fun t => control (Γ.w t)) s :=
    (analyticAt_const.mul (analyticAt_const.add hwa)).div (analyticAt_const.sub hwa) hden
  have hne : Γ.u =ᶠ[𝓝[≠] s] (fun t => control (Γ.w t)) := by
    filter_upwards [Γ.torus_dense s] with t ht
    rw [Γ.multiplier t ht.2.2.2.1 ht.2.2.1]
    exact (control_layerMultiplier (Γ.u t) ht.2.2.1).symm
  have he : Γ.u =ᶠ[𝓝 s] (fun t => control (Γ.w t)) :=
    ((Γ.u_meromorphic (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hca.meromorphicNFAt).mp hne
  exact ⟨hca.congr he.symm,he.eq_of_nhds⟩

end HarperSquare.ProveWalk
