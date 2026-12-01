import HarperSquare.ProveWalk.CircuitPeriodLattice
import HarperSquare.ProveWalk.MeromorphicUnitClosed

/-! Proposition 7.3 Step 2: complex-time translation from
a physical point carries its exact real-period lattice to the starting
orbit. Equality of coordinate germs retains the resolved states. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma orbit_physical_period_lattice {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (hhit : ∃ s : ℂ, ‖Γ.w s‖ = 1) (T : ℝ) :
    Preprint.OrbitPeriod Γ T ↔ ∃ n : ℤ, T = (n:ℝ)*(4*K x) := by
  obtain ⟨s,hs⟩ := complete_orbit_regular_unit_point Γ hhit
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
  exact (orbit_period_shift_iff Γ s T).symm.trans
    (circuit_period_lattice C hx m k hk (shiftOrbit Γ s) hua hza hinit T)

lemma orbit_physical_positive_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (hhit : ∃ s : ℂ, ‖Γ.w s‖ = 1) : Preprint.OrbitPeriod Γ (4*K x) :=
  (orbit_physical_period_lattice C Γ hx hhit _).mpr ⟨1,by norm_num⟩

lemma orbit_physical_least_period {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (hhit : ∃ s : ℂ, ‖Γ.w s‖ = 1) (T : ℝ) (hT : 0 < T)
    (hper : Preprint.OrbitPeriod Γ T) : 4*K x ≤ T := by
  obtain ⟨n,hn⟩ := (orbit_physical_period_lattice C Γ hx hhit T).mp hper
  have hnpos : (0:ℝ) < n := (mul_pos_iff_of_pos_right (square_period_pos x hx)).mp (hn ▸ hT)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr (by exact_mod_cast hnpos : (0:ℤ) < n))
  rw [hn]
  nlinarith [square_period_pos x hx]

lemma orbit_physical_simple {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (hhit : ∃ s : ℂ, ‖Γ.w s‖ = 1) (a b : ℝ)
    (he : (fun t : ℂ => (Γ.u (t+a),Γ.z (t+a))) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (Γ.u (t+b),Γ.z (t+b)))) : ∃ n : ℤ, a-b = (n:ℝ)*(4*K x) :=
  (orbit_physical_period_lattice C Γ hx hhit (a-b)).mp (orbit_period_of_shift_germ Γ a b he)

end HarperSquare.ProveWalk
