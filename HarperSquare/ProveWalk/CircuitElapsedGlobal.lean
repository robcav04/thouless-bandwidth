import HarperSquare.ProveWalk.CircuitElapsedLocal
import HarperSquare.ProveWalk.PhysicalPointMatching

/-! Proposition 7.3 Step 2: local flow uniqueness traces
the matched physical circuit for all real momentum, by meromorphic
continuation. In particular the multiplier and z retain their exact
physical values even at the two momentum stops. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma running_layer_multiplier (k : ℝ) (hk : Real.sin k ≠ 0) :
    layerMultiplier (rapidity k) = phase (-k) := by
  rw [← LayerProofs.control_phase_running k hk,
    layerMultiplier_control _ (LayerProofs.phase_running_nonstops k hk).1]

lemma circuit_elapsed_w_local {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    (fun k : ℝ => Γ.w (elapsedPrimitive (C.speed m) a k)) =ᶠ[𝓝 a] (fun k => phase (-k)) := by
  let τ := elapsedPrimitive (C.speed m) a
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  have hτ0 : (τ a:ℂ) = 0 := by simp [τ,elapsedPrimitive]
  have hτCont : ContinuousAt (fun k : ℝ => (τ k:ℂ)) a :=
    (elapsed_primitive_derivative (C.speed m) hc a a).ofReal_comp.continuousAt
  have hmap : Tendsto (fun k : ℝ => (τ k:ℂ)) (𝓝 a) (𝓝 (0:ℂ)) := by
    simpa only [hτ0] using hτCont.tendsto
  have hU : Γ.u 0 = (rapidity a:ℂ) := congrArg Prod.fst hinit
  have hui : Γ.u 0 ≠ -Complex.I := by
    rw [hU]
    intro he
    have him := congrArg Complex.im he
    norm_num at him
  filter_upwards [circuit_elapsed_local C hx m a hka Γ hua hza hinit,
    hmap.eventually hua.eventually_analyticAt,hmap.eventually (hua.continuousAt.eventually_ne hui),
    Real.continuous_sin.continuousAt.eventually_ne hka] with k hk hΓa hΓi hksin
  have hku : Γ.u (τ k:ℂ) = (rapidity k:ℂ) := congrArg Prod.fst hk
  rw [Γ.multiplier _ hΓa hΓi,hku]
  exact running_layer_multiplier k hksin

lemma circuit_elapsed_coordinates {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    (fun k : ℝ => Γ.z (elapsedPrimitive (C.speed m) a k)) = C.z m ∧
      (fun k : ℝ => Γ.w (elapsedPrimitive (C.speed m) a k)) = (fun k => phase (-k)) := by
  obtain ⟨hNFz,hNFw⟩ := orbit_elapsed_normal_forms Γ (C.speed m)
    (fun k => (C.charts m k).2.1) (fun k => (C.charts m k).2.2.2.1) a
  have hNFZ : MeromorphicNFOn (C.z m) univ := fun {_} _ =>
    (C.charts m _).1.meromorphicNFAt
  have hphase (k : ℝ) : AnalyticAt ℝ (fun r : ℝ => phase (-r)) k := by
    have hC : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z*Complex.I)) (k:ℂ) :=
      ((analyticAt_id.neg).mul analyticAt_const).cexp
    have hR := analytic_restrict_real _ k hC
    simpa only [phase,Complex.ofReal_neg] using hR
  have hNFP : MeromorphicNFOn (fun k : ℝ => phase (-k)) univ :=
    fun {k} _ => (hphase k).meromorphicNFAt
  refine ⟨?_,?_⟩
  · apply meromorphic_real_nf_eq_of_germ_at _ _ hNFz hNFZ a
    exact ((circuit_elapsed_local C hx m a hka Γ hua hza hinit).fun_comp Prod.snd).filter_mono nhdsWithin_le_nhds
  · apply meromorphic_real_nf_eq_of_germ_at _ _ hNFw hNFP a
    exact (circuit_elapsed_w_local C hx m a hka Γ hua hza hinit).filter_mono nhdsWithin_le_nhds

end HarperSquare.ProveWalk

