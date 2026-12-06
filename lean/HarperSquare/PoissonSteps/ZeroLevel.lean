import HarperSquare.ProveFlow.OneSiteAlgebra
import HarperSquare.ProveWalk.ScalarTimeChart

/-! The paragraph immediately following Proposition 7.2: direct substitution
at q = 1, u = i, followed by a local solution through z = 1. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps

theorem zero_level_substitution (f : Flux) (hf : f.q = 1) (z : ℂ) (hz : z ≠ 0) :
    D f Complex.I z = 0 ∧ layerMultiplier Complex.I = 0 ∧
    (Complex.I/(4*f.q)*Complex.I*z*deriv (D f Complex.I) z,
      -Complex.I/(4*f.q)*Complex.I*z*deriv (fun u => D f u z) Complex.I) =
      (0,(1+z^2)/2) := by
  have hD : D f Complex.I z = 0 := by
    rw [StopProofs.one_site_D f hf]
    simp [r]
  rw [ProveFlow.one_site_Dz f hf _ _ hz,
    ProveFlow.one_site_Du f hf _ _ Complex.I_ne_zero]
  simp only [hf, Nat.cast_one, r, Complex.inv_I, add_neg_cancel, zero_mul,
    mul_zero, layerMultiplier, sub_self, zero_div, true_and]
  refine ⟨hD,?_⟩
  apply Prod.ext
  · simp
  · dsimp only
    field_simp [hz]
    ring_nf
    simp [Complex.I_sq]
    ring

theorem zero_level_local_solution :
    ∃ z : ℂ → ℂ, z 0 = 1 ∧ AnalyticAt ℂ z 0 ∧
      HasDerivAt z 1 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), z t ≠ 0 ∧ HasDerivAt z ((1+z t^2)/2) t) ∧
      ¬ ∃ c : ℂ, z =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => c) := by
  let V : ℂ → ℂ := fun z => (1+z^2)/2
  obtain ⟨z,hz0,hza,hzd⟩ := ProveWalk.analytic_scalar_time_chart V 1
    (by dsimp [V]; fun_prop) (by norm_num [V])
  have hd : HasDerivAt z 1 0 := by simpa [V,hz0] using hzd.self_of_nhds
  refine ⟨z,hz0,hza,hd,?_,?_⟩
  · filter_upwards [hza.continuousAt.eventually_ne (by rw [hz0]; exact one_ne_zero),hzd]
      with t ht hdt
    exact ⟨ht,hdt⟩
  · rintro ⟨c,hc⟩
    obtain ⟨t,ht,hne⟩ := (hc.and (hd.eventually_ne one_ne_zero (c := c))).exists
    exact hne ht

end HarperSquare.PoissonSteps
