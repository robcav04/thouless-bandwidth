import HarperSquare.ProveWalk.OrbitElapsedDerivative
import HarperSquare.ProveWalk.PhysicalBranchVelocity
import HarperSquare.ProveWalk.RateODEUniqueness

/-! Proposition 7.3 Step 2: a complete orbit and its
matched physical branch agree after the actual elapsed-time change
of parameter. This is ordinary local flow uniqueness at a running state. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma circuit_elapsed_local {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    (fun k : ℝ => (Γ.u (elapsedPrimitive (C.speed m) a k),Γ.z (elapsedPrimitive (C.speed m) a k)))
      =ᶠ[𝓝 a] (fun k : ℝ => ((rapidity k:ℂ),C.z m k)) := by
  let τ := elapsedPrimitive (C.speed m) a
  let F : ℝ → TimePair := fun k => (Γ.u (τ k),Γ.z (τ k))
  let G : ℝ → TimePair := fun k => ((rapidity k:ℂ),C.z m k)
  have hU : Γ.u 0 = (rapidity a:ℂ) := congrArg Prod.fst hinit
  have hZ : Γ.z 0 = C.z m a := congrArg Prod.snd hinit
  have hu0 : Γ.u 0 ≠ 0 := by rw [hU]; exact (RowProofs.rapidity_controls a hka).1
  have hz0 : Γ.z 0 ≠ 0 := by
    rw [hZ]
    intro he
    have h := (C.charts m a).2.2.1
    rw [he,norm_zero] at h
    norm_num at h
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  have hτ : ContinuousAt (fun k : ℝ => (τ k:ℂ)) a :=
    (elapsed_primitive_derivative (C.speed m) hc a a).ofReal_comp.continuousAt
  have hτ0 : (τ a:ℂ) = 0 := by simp [τ,elapsedPrimitive]
  have hΓ : ContinuousAt (fun t : ℂ => (Γ.u t,Γ.z t)) (τ a:ℂ) := by
    rw [hτ0]
    exact (hua.prod hza).continuousAt
  have hF : ContinuousAt F a := ContinuousAt.comp (f := fun k : ℝ => (τ k:ℂ))
    (g := fun t : ℂ => (Γ.u t,Γ.z t)) (x := a) hΓ hτ
  have hG : ContinuousAt G a :=
    (StopProofs.rapidity_derivative a hka).ofReal_comp.continuousAt.prodMk (C.charts m a).1.continuousAt
  have hrate : ContinuousAt (fun k : ℝ => (C.speed m k:ℂ)) a :=
    (C.charts m a).2.1.differentiableAt.hasDerivAt.ofReal_comp.continuousAt
  have hFd : ∀ᶠ k in 𝓝 a, HasDerivAt F ((C.speed m k:ℂ) • Preprint.flowVelocity f (F k)) k :=
    orbit_elapsed_derivative Γ (C.speed m) hc a hu0 hz0 hua hza
  have hGd : ∀ᶠ k in 𝓝 a, HasDerivAt G ((C.speed m k:ℂ) • Preprint.flowVelocity f (G k)) k := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hka] with k hk
    exact C.branch_velocity hx m k hk
  have hFG : F a = G a := by
    change (Γ.u (τ a:ℂ),Γ.z (τ a:ℂ)) = _
    rw [hτ0]
    exact hinit
  have hp : (F a).1 ≠ 0 ∧ (F a).2 ≠ 0 := by
    change Γ.u (τ a:ℂ) ≠ 0 ∧ Γ.z (τ a:ℂ) ≠ 0
    rw [hτ0]
    exact ⟨hu0,hz0⟩
  exact analytic_rate_ode_unique (Preprint.flowVelocity f) (fun k : ℝ => (C.speed m k:ℂ))
    F G a (flowVelocity_analytic f (F a) hp) hrate hF hG hFd hGd hFG

end HarperSquare.ProveWalk
