import HarperSquare.ProveWalk.FreeSquareFlow
import HarperSquare.ProveWalk.MeanRegularity

/-! Proposition 6.5, Steps 1--2: use all q positive analytic
branches and their endpoint permutation from Proposition 5.5, without
the later physical-circuit theorem. Their summed time is the scan time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveWalk

lemma increasing_branch_root (f : Flux) (t : ℝ) (C : IncreasingBranches f t)
    (j : Fin f.q) (k : ℝ) : C.z j k ∈ tickRoots f k t := by
  simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot] using C.root j k

lemma increasing_branch_level (f : Flux) (t : ℝ) (ht : |t| < 4) (C : IncreasingBranches f t)
    (j : Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) : D f (rapidity k) (C.z j k) = (t:ℂ) :=
  ((prop6a_simple f k t hk ht).2 (C.z j k) (increasing_branch_root f t C j k)).2.1

lemma increasing_branch_Dtheta_real (f : Flux) (t : ℝ) (C : IncreasingBranches f t)
    (j : Fin f.q) (k : ℝ) : (Dtheta f (rapidity k) (C.z j k)).im = 0 := by
  have hp : phase (C.z j k).arg = C.z j k := by
    simpa only [C.unit j k,Complex.ofReal_one,one_mul,phase] using
      Complex.norm_mul_exp_arg_mul_I (C.z j k)
  rw [← hp]
  exact StopProofs.Dtheta_real f (rapidity k) (C.z j k).arg
    (fun a => prop6a_trace_real f (rapidity k) (phase a) (by simp [phase,Complex.norm_exp]))

lemma increasing_branch_Dz_ne_zero (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) :
    deriv (D f (rapidity k)) (C.z j k) ≠ 0 := by
  have hg := ((prop6a_simple f k t hk ht).2 (C.z j k)
    (increasing_branch_root f t C j k)).2.2
  intro he
  apply hg
  simp [Dtheta,he]

lemma scan_period_as_increasing_branches (f : Flux) (t : ℝ) (C : IncreasingBranches f t) :
    (∫ k in (0:ℝ)..2*Real.pi, R f k t) =
      ∑ j, ∫ k in (0:ℝ)..2*Real.pi, C.speed j k := by
  have he : (fun k => R f k t) = (fun k => ∑ j, C.speed j k) := funext C.density
  rw [he,intervalIntegral.integral_finsetSum]
  intro j hj
  have hc : Continuous (C.speed j) := continuous_iff_continuousAt.mpr
    (fun k => (C.analytic_speed j k).continuousAt)
  exact hc.intervalIntegrable _ _

/-- The first Hamiltonian coordinate agrees with the elapsed-time
normalization in the scan formula (3.4). -/
lemma physical_elapsed_velocity_fst (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) (z : ℂ)
    (hreal : (Dtheta f (rapidity k) z).im = 0) (hne : Dtheta f (rapidity k) z ≠ 0) :
    (elapsedSlope f k z:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),z)).1 =
      ((-rapidity k/Real.sin k:ℝ):ℂ) := by
  let d : ℝ := (Dtheta f (rapidity k) z).re
  have he : Dtheta f (rapidity k) z = (d:ℂ) := by
    apply Complex.ext <;> simp [d,hreal]
  have hd : d ≠ 0 := by
    intro hz
    apply hne
    rw [he,hz]
    simp
  have hs : elapsedSlope f k z = -(4*f.q:ℝ)/Real.sin k*d⁻¹ := by
    rw [elapsedSlope,phaseSlope,he]
    simp only [one_div,← Complex.ofReal_inv,Complex.ofReal_re]
  have hv : (Preprint.flowVelocity f ((rapidity k:ℂ),z)).1 =
      (rapidity k:ℂ)*(d:ℂ)/(4*(f.q:ℂ)) := by
    rw [← he]
    unfold Preprint.flowVelocity Dtheta
    dsimp only
    ring
  rw [hs,hv]
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  exact_mod_cast (show (-(4*f.q:ℝ)/Real.sin k*d⁻¹)*(rapidity k*d/(4*f.q)) =
    -rapidity k/Real.sin k by field_simp [hq,hd,hk] <;> ring)

/-- A running physical branch is the actual Hamiltonian orbit, with
its positive elapsed-time speed as the change of parameter. -/
lemma increasing_branch_velocity (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) :
    HasDerivAt (fun s : ℝ => ((rapidity s:ℂ),C.z j s))
      ((C.speed j k:ℂ) • Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)) k := by
  have hu := (RowProofs.rapidity_controls k hk).1
  have hz : C.z j k ≠ 0 := by intro he; simpa [he] using C.unit j k
  have hDz := increasing_branch_Dz_ne_zero f t ht C j k hk
  have hDθ := ((prop6a_simple f k t hk ht).2 (C.z j k)
    (increasing_branch_root f t C j k)).2.2
  have hfirst : (C.speed j k:ℂ)*(Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).1 =
      ((-rapidity k/Real.sin k:ℝ):ℂ) := by
    rw [C.running_speed j k hk]
    exact physical_elapsed_velocity_fst f k hk (C.z j k)
      (increasing_branch_Dtheta_real f t C j k) hDθ
  have ha := (StopProofs.rapidity_derivative k hk).ofReal_comp
  have hb := (C.analytic_z j k).differentiableAt.hasDerivAt
  have hcomp := StopProofs.bivariate_chain_rule (fun p : TimePair => D f p.1 p.2)
    (fun s => (rapidity s:ℂ)) (C.z j) ((-rapidity k/Real.sin k:ℝ):ℂ)
    (deriv (C.z j) k) k (StopProofs.D_joint_differentiable f (rapidity k) (C.z j k) hu hz) ha hb
  have hlevel : (fun s : ℝ => D f (rapidity s) (C.z j s)) =ᶠ[𝓝 k] (fun _ => (t:ℂ)) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hk] with s hs
    exact increasing_branch_level f t ht C j s hs
  have hzero := (hcomp.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const k (t:ℂ))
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

lemma increasing_branch_regular (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) :
    levelDifferential f ((rapidity k:ℂ),C.z j k) ≠ 0 := by
  have hu := (RowProofs.rapidity_controls k hk).1
  have hz : C.z j k ≠ 0 := by intro he; simpa [he] using C.unit j k
  have hDz := increasing_branch_Dz_ne_zero f t ht C j k hk
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt f.q_pos)
  have hVu : (Preprint.flowVelocity f ((rapidity k:ℂ),C.z j k)).1 ≠ 0 := by
    change Complex.I/(4*(f.q:ℂ))*(rapidity k:ℂ)*(C.z j k)*
      deriv (D f (rapidity k)) (C.z j k) ≠ 0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hq)) hu) hz) hDz
  intro hα
  have he := hamiltonianVelocity_eq_flow f ((rapidity k:ℂ),C.z j k) ⟨hu,hz⟩
  apply hVu
  rw [← he]
  simp [hamiltonianVelocity,hα]

lemma analytic_node_curve_derivative (a b : TimePair → ℂ) (γ : ℝ → TimePair)
    (k : ℝ) (v : TimePair) (ha : AnalyticAt ℂ a (γ k)) (hb : AnalyticAt ℂ b (γ k))
    (hγ : HasDerivAt γ v k) :
    HasDerivAt (fun s => (a (γ s),b (γ s))) (nodeDifferential a b (γ k) v) k := by
  have hF := (ha.differentiableAt.hasFDerivAt.prodMk hb.differentiableAt.hasFDerivAt).restrictScalars ℝ
  have he := hF.comp_hasDerivAt k hγ
  change HasDerivAt (fun s => (a (γ s),b (γ s)))
    (fderiv ℂ a (γ k) v,fderiv ℂ b (γ k) v) k at he
  simpa only [nodeDifferential_apply] using! he

end HarperSquare.ProveWalk
