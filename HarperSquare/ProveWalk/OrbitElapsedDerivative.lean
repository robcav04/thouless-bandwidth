import HarperSquare.ProveWalk.ElapsedPrimitive
import HarperSquare.ProveWalk.CompleteOrbitUniqueness
import HarperSquare.ProveWalk.RealMeromorphicTime

/-! Proposition 7.3 Step 2: pull the actual complete
orbit back by a physical branch's analytic elapsed-time integral.
The derivative has precisely that branch's scalar time rate. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma orbit_elapsed_derivative {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (speed : ℝ → ℝ) (hc : Continuous speed) (a : ℝ)
    (hu : Γ.u 0 ≠ 0) (hz : Γ.z 0 ≠ 0) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0) :
    ∀ᶠ k in 𝓝 a, HasDerivAt
      (fun r : ℝ => (Γ.u (elapsedPrimitive speed a r),Γ.z (elapsedPrimitive speed a r)))
      ((speed k:ℂ) • Preprint.flowVelocity f
        (Γ.u (elapsedPrimitive speed a k),Γ.z (elapsedPrimitive speed a k))) k := by
  have hT : ContinuousAt (fun k : ℝ => (elapsedPrimitive speed a k:ℂ)) a :=
    Complex.continuous_ofReal.continuousAt.comp (elapsed_primitive_derivative speed hc a a).continuousAt
  have hT0 : (elapsedPrimitive speed a a:ℂ) = 0 := by simp [elapsedPrimitive]
  have hmap : Tendsto (fun k : ℝ => (elapsedPrimitive speed a k:ℂ)) (𝓝 a) (𝓝 (0:ℂ)) := by
    simpa only [hT0] using hT.tendsto
  filter_upwards [hmap.eventually (orbit_near_velocity Γ 0 hu hz hua hza)] with k hk
  simpa only [Function.comp_def] using!
    hk.scomp k (elapsed_primitive_derivative speed hc a k).ofReal_comp

lemma orbit_elapsed_normal_forms {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (speed : ℝ → ℝ) (ha : ∀ k, AnalyticAt ℝ speed k) (hne : ∀ k, speed k ≠ 0) (a : ℝ) :
    MeromorphicNFOn (fun k : ℝ => Γ.z (elapsedPrimitive speed a k)) univ ∧
      MeromorphicNFOn (fun k : ℝ => Γ.w (elapsedPrimitive speed a k)) univ := by
  have hZ := meromorphic_nf_on_restrict_real Γ.z Γ.z_meromorphic
  have hW := meromorphic_nf_on_restrict_real Γ.w Γ.w_meromorphic
  constructor
  · intro k _
    exact (hZ (mem_univ (elapsedPrimitive speed a k))).comp_analyticAt
      (elapsed_primitive_analytic speed ha hne a k)
  · intro k _
    exact (hW (mem_univ (elapsedPrimitive speed a k))).comp_analyticAt
      (elapsed_primitive_analytic speed ha hne a k)

end HarperSquare.ProveWalk
