import HarperSquare.ProveWalk.FlowAnalytic
import HarperSquare.ProveWalk.MeromorphicGermBridge

/-! Proposition 7.3, Step 2: a regular affine state
determines the complete coordinate orbit. Normal forms retain equality
at zeros and poles after the meromorphic identity principle. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_nf_eq_of_germ (f g : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hg : MeromorphicNFOn g univ) (h0 : f =ᶠ[𝓝[≠] (0:ℂ)] g) : f = g := by
  have hall := meromorphic_germ_global f g hf.meromorphicOn hg.meromorphicOn h0
  funext s
  exact (((hf (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (mem_univ s))).mp (hall s)).eq_of_nhds

lemma orbit_near_velocity {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (s : ℂ) (hu : Γ.u s ≠ 0) (hz : Γ.z s ≠ 0)
    (hua : AnalyticAt ℂ Γ.u s) (hza : AnalyticAt ℂ Γ.z s) :
    ∀ᶠ t in 𝓝 s, HasDerivAt (fun a => (Γ.u a,Γ.z a))
      (Preprint.flowVelocity f (Γ.u t,Γ.z t)) t := by
  filter_upwards [hua.eventually_analyticAt,hza.eventually_analyticAt,
    hua.continuousAt.eventually_ne hu,hza.continuousAt.eventually_ne hz] with t htU htZ htU0 htZ0
  have h := Γ.equation t htU0 htZ0 htU htZ
  exact h.2.1.prodMk h.2.2

lemma complete_orbits_equal {f : Flux} {x : ℝ} (Γ Δ : Preprint.CompleteLevelOrbit f x)
    (hu : Γ.u 0 ≠ 0) (hz : Γ.z 0 ≠ 0)
    (hΓu : AnalyticAt ℂ Γ.u 0) (hΓz : AnalyticAt ℂ Γ.z 0)
    (hΔu : AnalyticAt ℂ Δ.u 0) (hΔz : AnalyticAt ℂ Δ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = (Δ.u 0,Δ.z 0)) :
    Γ.u = Δ.u ∧ Γ.z = Δ.z ∧ Γ.w = Δ.w := by
  have heU : Γ.u 0 = Δ.u 0 := congrArg Prod.fst hinit
  have heZ : Γ.z 0 = Δ.z 0 := congrArg Prod.snd hinit
  have hΔU0 : Δ.u 0 ≠ 0 := by rwa [← heU]
  have hΔZ0 : Δ.z 0 ≠ 0 := by rwa [← heZ]
  have hlocal := level_solution_germ_unique f (fun t => (Γ.u t,Γ.z t)) (fun t => (Δ.u t,Δ.z t))
    (hΓu.prod hΓz) (hΔu.prod hΔz) (orbit_near_velocity Γ 0 hu hz hΓu hΓz)
    (orbit_near_velocity Δ 0 hΔU0 hΔZ0 hΔu hΔz) hinit ⟨hu,hz⟩
  have hU : Γ.u = Δ.u := meromorphic_nf_eq_of_germ Γ.u Δ.u Γ.u_meromorphic Δ.u_meromorphic
    ((hlocal.fun_comp Prod.fst).filter_mono nhdsWithin_le_nhds)
  have hZ : Γ.z = Δ.z := meromorphic_nf_eq_of_germ Γ.z Δ.z Γ.z_meromorphic Δ.z_meromorphic
    ((hlocal.fun_comp Prod.snd).filter_mono nhdsWithin_le_nhds)
  refine ⟨hU,hZ,?_⟩
  apply meromorphic_nf_eq_of_germ Γ.w Δ.w Γ.w_meromorphic Δ.w_meromorphic
  filter_upwards [Γ.torus_dense 0,Δ.torus_dense 0] with t htΓ htΔ
  rw [Γ.multiplier t htΓ.2.2.2.1 htΓ.2.2.1,
    Δ.multiplier t htΔ.2.2.2.1 htΔ.2.2.1,hU]

end HarperSquare.ProveWalk
