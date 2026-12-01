import HarperSquare.ProveWalk.PhysicalCircuitsGiven
import HarperSquare.ProveWalk.MeanBranches

/-! Proposition 7.3 Step 2: every Proposition 7.1 branch,
in either orientation, follows the actual Hamiltonian field with
its stated elapsed-time rate. The computation is the same as the
physical branch equation in Proposition 6.5. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Polynomial
namespace HarperSquare.ProveWalk

lemma circuit_branch_root {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (j : Fin (2*f.q)) (k : ℝ) : C.z j k ∈ tickRoots f k (4*x) := by
  simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot] using (C.charts j k).2.2.2.2

lemma circuit_branch_level {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x) (hx : |x| < 1)
    (j : Fin (2*f.q)) (k : ℝ) (hk : Real.sin k ≠ 0) :
    D f (rapidity k) (C.z j k) = ((4*x:ℝ):ℂ) := by
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  exact ((prop6a_simple f k (4*x) hk ht).2 (C.z j k) (circuit_branch_root C j k)).2.1

lemma circuit_branch_Dtheta_real {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (j : Fin (2*f.q)) (k : ℝ) : (Dtheta f (rapidity k) (C.z j k)).im = 0 := by
  have hp : phase (C.z j k).arg = C.z j k := by
    simpa only [(C.charts j k).2.2.1,Complex.ofReal_one,one_mul,phase] using
      Complex.norm_mul_exp_arg_mul_I (C.z j k)
  rw [← hp]
  exact StopProofs.Dtheta_real f (rapidity k) (C.z j k).arg
    (fun a => prop6a_trace_real f (rapidity k) (phase a) (by simp [phase,Complex.norm_exp]))

lemma circuit_branch_Dz_ne_zero {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x) (hx : |x| < 1)
    (j : Fin (2*f.q)) (k : ℝ) (hk : Real.sin k ≠ 0) :
    deriv (D f (rapidity k)) (C.z j k) ≠ 0 := by
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have hg := ((prop6a_simple f k (4*x) hk ht).2 (C.z j k) (circuit_branch_root C j k)).2.2
  intro he
  apply hg
  simp [Dtheta,he]

lemma PhysicalCircuitData.branch_velocity {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (j : Fin (2*f.q)) (k : ℝ) (hk : Real.sin k ≠ 0) :
    HasDerivAt (fun s : ℝ => ((rapidity s:ℂ),C.z j s))
      ((C.speed j k:ℂ) • Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)) k := by
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have hu := (RowProofs.rapidity_controls k hk).1
  have hz : C.z j k ≠ 0 := by intro he; simpa [he] using (C.charts j k).2.2.1
  have hDz := circuit_branch_Dz_ne_zero C hx j k hk
  have hDθ := ((prop6a_simple f k (4*x) hk ht).2 (C.z j k)
    (circuit_branch_root C j k)).2.2
  have hfirst : (C.speed j k:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).1 =
      ((-rapidity k/Real.sin k:ℝ):ℂ) := by
    rw [(C.running k hk).2.2 j]
    exact physical_elapsed_velocity_fst f k hk (C.z j k)
      (circuit_branch_Dtheta_real C j k) hDθ
  have ha := (StopProofs.rapidity_derivative k hk).ofReal_comp
  have hb := (C.charts j k).1.differentiableAt.hasDerivAt
  have hcomp := StopProofs.bivariate_chain_rule (fun p : TimePair => D f p.1 p.2)
    (fun s => (rapidity s:ℂ)) (C.z j) ((-rapidity k/Real.sin k:ℝ):ℂ)
    (deriv (C.z j) k) k (StopProofs.D_joint_differentiable f (rapidity k) (C.z j k) hu hz) ha hb
  have hlevel : (fun s : ℝ => D f (rapidity s) (C.z j s)) =ᶠ[𝓝 k] (fun _ => ((4*x:ℝ):ℂ)) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hk] with s hs
    exact circuit_branch_level C hx j s hs
  have hzero := (hcomp.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const k ((4*x:ℝ):ℂ))
  have hflow :
      (Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).1*
          deriv (fun u => D f u (C.z j k)) (rapidity k)+
      (Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).2*
          deriv (D f (rapidity k)) (C.z j k) = 0 := by
    unfold Preprint.flowVelocity
    dsimp only
    ring
  have hsecond : deriv (C.z j) k =
      (C.speed j k:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).2 := by
    apply mul_right_cancel₀ hDz
    rw [← hfirst] at hzero
    linear_combination hzero-(C.speed j k:ℂ)*hflow
  have he : (((-rapidity k/Real.sin k:ℝ):ℂ),deriv (C.z j) k) =
      (C.speed j k:ℂ) • Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k) := by
    apply Prod.ext
    · change _ = (C.speed j k:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).1
      exact hfirst.symm
    · change _ = (C.speed j k:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).2
      exact hsecond
  rw [← he]
  exact ha.prodMk hb


end HarperSquare.ProveWalk
