import HarperSquare.ProveWalk.CayleyPolynomial
import HarperSquare.ProveWalk.BranchStrip

/-! Proposition 6.5, Step 2: the physical branches continue
on the same complex level. Clear denominators before applying the identity
principle, so that the proof includes the two real stopped momenta. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

def cayleyLevelResidual (f : Flux) (x : ℝ) (w z : ℂ) : ℂ :=
  levelPolynomialEval (complexMomentum w) z (cayleyTracePolynomial f)-
    (4*x:ℂ)*(z*(1-complexMomentum w^2))^f.q

def branchStripInterior {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) : Set ℂ :=
  {w | w.re ∈ Ioo (-1) (2*Real.pi+1) ∧ |w.im| < S.radius}

lemma branchStripInterior_preconnected {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) : IsPreconnected (branchStripInterior S) := by
  have hc : Convex ℝ (branchStripInterior S) := by
    convert ((convex_Ioo (𝕜 := ℝ) (-1:ℝ) (2*Real.pi+1)).linear_preimage Complex.reLm).inter
      ((convex_Ioo (𝕜 := ℝ) (-S.radius) S.radius).linear_preimage Complex.imLm) using 1
    ext w
    simp [branchStripInterior,abs_lt]
  exact hc.isPreconnected

lemma BranchStrip.level_residual {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) :
    ∀ w ∈ branchStripInterior S, cayleyLevelResidual f x w (S.z j w) = 0 := by
  let F : ℂ → ℂ := fun w => cayleyLevelResidual f x w (S.z j w)
  have hF : AnalyticOnNhd ℂ F (branchStripInterior S) := by
    intro w hw
    have hZ := S.analytic_z j w ⟨hw.1.1.le,hw.1.2.le⟩ hw.2
    have hE := complexMomentum_analytic w
    have hp := bivariate_polynomial_analytic (cayleyTracePolynomial f)
      complexMomentum (S.z j) w hE hZ
    exact hp.sub (analyticAt_const.mul ((hZ.mul (analyticAt_const.sub (hE.pow 2))).pow f.q))
  have hcenter : ((Real.pi/2:ℝ):ℂ) ∈ branchStripInterior S := by
    constructor
    · simp only [Complex.ofReal_re,mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
    · simpa only [Complex.ofReal_im,abs_zero] using S.positive
  have he : (fun k : ℝ => F k) =ᶠ[𝓝 (Real.pi/2)] (fun _ => (0:ℂ)) := by
    have hs : Real.sin (Real.pi/2) ≠ 0 := by simp
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with k hk
    have hz : C.z j k ≠ 0 := by intro he; simpa [he] using C.unit j k
    have hn := LayerProofs.phase_running_nonstops k hk
    change cayleyLevelResidual f x k (S.z j k) = 0
    unfold cayleyLevelResidual
    rw [S.real_z,complexMomentum_real,cayleyTracePolynomial_eval f _ _ hn.1 hn.2 hz,
      LayerProofs.control_phase_running k hk,increasing_branch_level f (4*x) ht C j k hk]
    push_cast
    ring
  have hzero := complex_identity_of_real_germ (branchStripInterior S)
    (branchStripInterior_preconnected S) F (fun _ => 0) hF
    (fun _ _ => analyticAt_const) (Real.pi/2) hcenter he
  exact fun w hw => hzero hw

end HarperSquare.ProveWalk
