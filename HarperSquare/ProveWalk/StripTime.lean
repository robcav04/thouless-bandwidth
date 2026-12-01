import HarperSquare.ProveWalk.TimeResidual
import HarperSquare.ProveWalk.PhysicalTimeEquation
import HarperSquare.ProveWalk.ShiftedLevel

/-! Proposition 6.5, Step 2: continue the cleared elapsed-time
equation along with the level equation. Off the real stops it gives
the actual complex velocity and excludes a vanishing phase derivative. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

lemma BranchStrip.time_residual {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (ht : |t| < 4) (j : Fin f.q) :
    ∀ w ∈ branchStripInterior S,
      cayleyTimePolynomial f (complexMomentum w) (S.z j w) (S.speed j w) = 0 := by
  let F : ℂ → ℂ := fun w => cayleyTimePolynomial f (complexMomentum w) (S.z j w) (S.speed j w)
  have hF : AnalyticOnNhd ℂ F (branchStripInterior S) := by
    intro w hw
    exact cayley_time_polynomial_analytic f complexMomentum (S.z j) (S.speed j) w
      (complexMomentum_analytic w) (S.analytic_z j w ⟨hw.1.1.le,hw.1.2.le⟩ hw.2)
      (S.analytic_speed j w ⟨hw.1.1.le,hw.1.2.le⟩ hw.2)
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
    change cayleyTimePolynomial f (complexMomentum k) (S.z j k) (S.speed j k) = 0
    rw [S.real_z,S.real_speed,complexMomentum_real,
      cayley_time_polynomial_factor f _ _ _ hn.1 hn.2 hz,LayerProofs.control_phase_running k hk,
      increasing_branch_time_equation f t ht C j k hk]
    simp
  have hzero := complex_identity_of_real_germ (branchStripInterior S)
    (branchStripInterior_preconnected S) F (fun _ => 0) hF
    (fun _ _ => analyticAt_const) (Real.pi/2) hcenter he
  exact fun w hw => hzero hw

lemma BranchStrip.complex_time_equation {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (w : ℂ)
    (hw : w ∈ branchStripInterior S) (him : w.im ≠ 0) :
    S.speed j w*Dtheta f (complexRapidity w) (S.z j w) =
      -(2*(f.q:ℂ))*r (complexRapidity w) := by
  have hz := S.z_ne_zero ht j w hw
  have hn := complexMomentum_nonstops w him
  have hden : 1-complexMomentum w^2 ≠ 0 := by
    rw [show 1-complexMomentum w^2 = (1-complexMomentum w)*(1+complexMomentum w) by ring]
    apply mul_ne_zero (sub_ne_zero.mpr hn.1.symm)
    intro he
    apply hn.2
    linear_combination he
  have hscale : (S.z j w*(1-complexMomentum w^2))^f.q ≠ 0 := pow_ne_zero _ (mul_ne_zero hz hden)
  have he := S.time_residual ht j w hw
  rw [cayley_time_polynomial_factor f _ _ _ hn.1 hn.2 hz] at he
  have hh := (mul_eq_zero.mp he).resolve_left hscale
  change S.speed j w*Dtheta f (complexRapidity w) (S.z j w)+
    2*(f.q:ℂ)*r (complexRapidity w) = 0 at hh
  linear_combination hh

lemma BranchStrip.complex_Dtheta_ne_zero {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (w : ℂ)
    (hw : w ∈ branchStripInterior S) (him : w.im ≠ 0) :
    Dtheta f (complexRapidity w) (S.z j w) ≠ 0 := by
  have he := S.complex_time_equation ht j w hw him
  have hn := complexMomentum_nonstops w him
  have hr : r (complexRapidity w) ≠ 0 := LayerProofs.r_control_ne_zero _
    (Complex.exp_ne_zero _) hn.1 hn.2
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  intro hz
  rw [hz,mul_zero] at he
  have htwo : (2:ℂ) ≠ 0 := by norm_num
  exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero htwo hq)) hr) he.symm

end HarperSquare.ProveWalk
