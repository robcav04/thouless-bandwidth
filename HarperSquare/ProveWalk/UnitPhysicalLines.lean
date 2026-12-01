import HarperSquare.ProveWalk.MeromorphicUnitClosed
import HarperSquare.ProveWalk.CircuitPhysicalReal
import HarperSquare.ProveWalk.OrbitTranslation

/-! Proposition 7.3 Step 2: real time through a physical
point traces a whole physical horizontal line. Affine running points
follow by flow uniqueness; closedness retains the resolved stops. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma regular_unit_time_physical_line {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (s : ℂ) (hs : RegularUnitTime Γ s) :
    ∀ v : ℝ, ‖Γ.w (s+v)‖ = 1 := by
  obtain ⟨k,m,hk,hu,hw,hz⟩ := physical_circuit_matches_unit_point C Γ hx s
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2
  have hua : AnalyticAt ℂ (shiftOrbit Γ s).u 0 := by
    change AnalyticAt ℂ (fun t => Γ.u (t+s)) 0
    exact (analytic_translate_iff Γ.u s 0).mpr (by simpa only [zero_add] using hs.2.2.2.2.2.2.1)
  have hza : AnalyticAt ℂ (shiftOrbit Γ s).z 0 := by
    change AnalyticAt ℂ (fun t => Γ.z (t+s)) 0
    exact (analytic_translate_iff Γ.z s 0).mpr (by simpa only [zero_add] using hs.2.2.2.2.2.2.2)
  have hinit : ((shiftOrbit Γ s).u 0,(shiftOrbit Γ s).z 0) = ((rapidity k:ℂ),C.z m k) := by
    change (Γ.u (0+s),Γ.z (0+s)) = _
    simp only [zero_add,hu,hz]
  intro v
  have h := (circuit_real_physical C hx m k hk (shiftOrbit Γ s) hua hza hinit v).1
  change ‖Γ.w ((v:ℂ)+s)‖ = 1 at h
  simpa only [add_comm] using h

lemma unit_time_physical_line {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (s : ℂ) (hs : ‖Γ.w s‖ = 1) :
    ∀ v : ℝ, ‖Γ.w (s+v)‖ = 1 := by
  intro v
  let E : Set ℂ := {t | ‖Γ.w (t+v)‖ = 1}
  have hE : IsClosed E := (meromorphic_nf_unit_closed Γ.w Γ.w_meromorphic).preimage
    (continuous_id.add continuous_const)
  have hsub : {t | RegularUnitTime Γ t} ⊆ E := by
    intro t ht
    exact regular_unit_time_physical_line C Γ hx t ht v
  exact (hE.closure_subset_iff.mpr hsub) (unit_time_mem_closure_regular Γ s hs)

end HarperSquare.ProveWalk
