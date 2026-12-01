import HarperSquare.ProveWalk.OrbitTranslation
import HarperSquare.ProveWalk.MeromorphicUnitSelection

/-! Proposition 7.3 Step 2: real periods of the complete
coordinate orbit are preserved by complex-time translation. At poles
these are equalities of germs, with normal forms retaining point values. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma orbit_period_value {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) (T : ℝ)
    (hper : Preprint.OrbitPeriod Γ T) (s : ℂ) :
    (Γ.u (s+T),Γ.z (s+T)) = (Γ.u s,Γ.z s) := by
  have hU : (fun t : ℂ => Γ.u (t+T)) =ᶠ[𝓝[≠] s] Γ.u := (hper s).fun_comp Prod.fst
  have hZ : (fun t : ℂ => Γ.z (t+T)) =ᶠ[𝓝[≠] s] Γ.z := (hper s).fun_comp Prod.snd
  have hu := (((shiftOrbit Γ T).u_meromorphic (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (Γ.u_meromorphic (mem_univ s))).mp hU
  have hz := (((shiftOrbit Γ T).z_meromorphic (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (Γ.z_meromorphic (mem_univ s))).mp hZ
  exact Prod.ext hu.eq_of_nhds hz.eq_of_nhds

lemma orbit_period_of_affine_return {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hu : Γ.u 0 ≠ 0) (hz : Γ.z 0 ≠ 0) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (T : ℝ) (hreturn : (Γ.u T,Γ.z T) = (Γ.u 0,Γ.z 0)) : Preprint.OrbitPeriod Γ T := by
  have hUr : Γ.u T = Γ.u 0 := congrArg Prod.fst hreturn
  have hZr : Γ.z T = Γ.z 0 := congrArg Prod.snd hreturn
  have huT : Γ.u T ≠ 0 := by rw [hUr]; exact hu
  have hzT : Γ.z T ≠ 0 := by rw [hZr]; exact hz
  have huaT := meromorphic_nf_analytic_of_ne_zero Γ.u T (Γ.u_meromorphic (mem_univ _)) huT
  have hzaT := meromorphic_nf_analytic_of_ne_zero Γ.z T (Γ.z_meromorphic (mem_univ _)) hzT
  have huaS : AnalyticAt ℂ (shiftOrbit Γ T).u 0 := by
    change AnalyticAt ℂ (fun t : ℂ => Γ.u (t+T)) 0
    exact (analytic_translate_iff Γ.u T 0).mpr (by simpa only [zero_add] using huaT)
  have hzaS : AnalyticAt ℂ (shiftOrbit Γ T).z 0 := by
    change AnalyticAt ℂ (fun t : ℂ => Γ.z (t+T)) 0
    exact (analytic_translate_iff Γ.z T 0).mpr (by simpa only [zero_add] using hzaT)
  have hinit : (Γ.u 0,Γ.z 0) = ((shiftOrbit Γ T).u 0,(shiftOrbit Γ T).z 0) := by
    change (Γ.u 0,Γ.z 0) = (Γ.u (0+T),Γ.z (0+T))
    simpa only [zero_add] using hreturn.symm
  have h := complete_orbits_equal Γ (shiftOrbit Γ T) hu hz hua hza huaS hzaS hinit
  intro s
  filter_upwards [] with t
  exact Prod.ext (congrFun h.1 t).symm (congrFun h.2.1 t).symm

lemma orbit_period_shift_iff {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (s : ℂ) (T : ℝ) : Preprint.OrbitPeriod (shiftOrbit Γ s) T ↔ Preprint.OrbitPeriod Γ T := by
  constructor
  · intro hper r
    filter_upwards [] with t
    have h := orbit_period_value (shiftOrbit Γ s) T hper (t-s)
    change (Γ.u ((t-s+T)+s),Γ.z ((t-s+T)+s)) = (Γ.u (t-s+s),Γ.z (t-s+s)) at h
    have h₁ : (t-s+T)+s = t+T := by ring
    have h₂ : t-s+s = t := by ring
    simpa only [h₁,h₂] using h
  · intro hper r
    filter_upwards [] with t
    have h := orbit_period_value Γ T hper (t+s)
    change (Γ.u ((t+T)+s),Γ.z ((t+T)+s)) = (Γ.u (t+s),Γ.z (t+s))
    have he : (t+T)+s = (t+s)+T := by ring
    simpa only [he] using h

end HarperSquare.ProveWalk


