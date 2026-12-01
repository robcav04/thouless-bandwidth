import HarperSquare.ProveWalk.MeromorphicUnitSelection
import HarperSquare.ProveWalk.PhysicalCircuitsGiven
import HarperSquare.ProveWalk.FixedOrbitInitial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Proposition 7.3 Step 2: the selected unit-circle
point is an actual running physical state. Chambers and unitarity
identify its z-coordinate with one of Proposition 7.1's branches. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Polynomial
namespace HarperSquare.ProveWalk

lemma unit_multiplier_running (w : ℂ) (hw : ‖w‖ = 1) (hw1 : w ≠ 1) (hwm : w ≠ -1) :
    ∃ k : ℝ, Real.sin k ≠ 0 ∧ phase (-k) = w ∧ control w = (rapidity k:ℂ) := by
  let k : ℝ := -w.arg
  have hp : phase (-k) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h
    simpa only [Complex.ofReal_one,one_mul,phase,k,neg_neg] using h
  have hk : Real.sin k ≠ 0 := by
    intro hs
    have he : w = (Real.cos k:ℂ) := by
      rw [← hp,LayerProofs.phase_real_imag]
      simp [Real.cos_neg,Real.sin_neg,hs]
    have hcos : Real.cos k^2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq k]
    rcases sq_eq_one_iff.mp hcos with hc | hc
    · apply hw1
      rw [he,hc]
      norm_num
    · apply hwm
      rw [he,hc]
      norm_num
  refine ⟨k,hk,hp,?_⟩
  rw [← hp]
  exact LayerProofs.control_phase_running k hk

lemma orbit_unit_tick_root {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hx : |x| < 1) (s : ℂ) (hw : ‖Γ.w s‖ = 1) (hw1 : Γ.w s ≠ 1) (hwm : Γ.w s ≠ -1)
    (hu : Γ.u s ≠ 0) (hz : Γ.z s ≠ 0) (hui : Γ.u s ≠ -Complex.I)
    (hua : AnalyticAt ℂ Γ.u s) (hza : AnalyticAt ℂ Γ.z s) :
    ∃ k : ℝ, Real.sin k ≠ 0 ∧ Γ.u s = (rapidity k:ℂ) ∧ Γ.w s = phase (-k) ∧
      (tiedTick f k (4*x)).charpoly.eval (Γ.z s) = 0 ∧ ‖Γ.z s‖ = 1 := by
  obtain ⟨k,hk,hphase,hcontrol⟩ := unit_multiplier_running (Γ.w s) hw hw1 hwm
  have hrecover : control (Γ.w s) = Γ.u s := by
    rw [Γ.multiplier s hua hui]
    exact control_layerMultiplier (Γ.u s) hui
  have hur : Γ.u s = (rapidity k:ℂ) := hrecover.symm.trans hcontrol
  have hlevel := (Γ.equation s hu hz hua hza).1
  have hlevel' : D f (Γ.u s) (Γ.z s) = ((4*x:ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using hlevel
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have hr : (tiedTick f k (4*x)).charpoly.eval (Γ.z s) = 0 := by
    rw [prop7_tied_tick_polynomial f k (4*x) hk ht (Γ.z s) hz,← hur,hlevel',sub_self,mul_zero]
  refine ⟨k,hk,hur,hphase.symm,hr,?_⟩
  exact RowProofs.unitary_root_norm (tiedTick f k (4*x)) (tick_unitary f _ _ k) (Γ.z s) hr

lemma physical_circuit_matches_unit_point {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (s : ℂ)
    (hw : ‖Γ.w s‖ = 1) (hw1 : Γ.w s ≠ 1) (hwm : Γ.w s ≠ -1)
    (hu : Γ.u s ≠ 0) (hz : Γ.z s ≠ 0) (hui : Γ.u s ≠ -Complex.I)
    (hua : AnalyticAt ℂ Γ.u s) (hza : AnalyticAt ℂ Γ.z s) :
    ∃ k : ℝ, ∃ m : Fin (2*f.q), Real.sin k ≠ 0 ∧ Γ.u s = (rapidity k:ℂ) ∧
      Γ.w s = phase (-k) ∧ C.z m k = Γ.z s := by
  obtain ⟨k,hk,hur,hphase,hr,hnorm⟩ := orbit_unit_tick_root Γ hx s hw hw1 hwm hu hz hui hua hza
  have hmem : Γ.z s ∈ tickRoots f k (4*x) := by
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
  rw [(C.running k hk).2.1] at hmem
  obtain ⟨m,hm,hme⟩ := Finset.mem_image.mp hmem
  exact ⟨k,m,hk,hur,hphase,hme⟩

end HarperSquare.ProveWalk

