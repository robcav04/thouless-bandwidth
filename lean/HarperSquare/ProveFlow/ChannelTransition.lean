import HarperSquare.ProveFlow.ChannelCharts
import HarperSquare.ProveFlow.TorusChanges

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

theorem bivariate_chain_complex (H : ℂ × ℂ → ℂ) (a b : ℂ → ℂ) (a' b' t : ℂ)
    (hH : DifferentiableAt ℂ H (a t,b t)) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => H (a s,b s))
      (a'*deriv (fun u => H (u,b t)) (a t)+b'*deriv (fun z => H (a t,z)) (b t)) t := by
  have h := hH.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hb)
  have h1 := hH.hasFDerivAt.comp_hasDerivAt (a t)
    ((hasDerivAt_id (a t)).prodMk (hasDerivAt_const (a t) (b t)))
  have h2 := hH.hasFDerivAt.comp_hasDerivAt (b t)
    ((hasDerivAt_const (b t) (a t)).prodMk (hasDerivAt_id (b t)))
  simp only [Function.comp_def,id_eq] at h1 h2
  rw [h1.deriv,h2.deriv]
  convert h using 1
  · rfl
  · exact (clm_pair_apply (fderiv ℂ H (a t,b t)) a' b').symm

theorem r_hasDerivAt (u : ℂ) (hu : u ≠ 0) : HasDerivAt r (1-u⁻¹^2) u := by
  have hi : HasDerivAt (fun u : ℂ => u⁻¹) (-u⁻¹^2) u := by
    simpa only [inv_pow] using hasDerivAt_inv hu
  unfold r
  simpa only [Pi.add_def,id_eq,sub_eq_add_neg] using (hasDerivAt_id u).add hi

def channelUJac (c : Bool) (u z : ℂ) : ℂ := if c then (1-u⁻¹^2)/z else (1-u⁻¹^2)*z
def channelZJac (c : Bool) (u z : ℂ) : ℂ := if c then -r u/z^2 else r u

theorem channelU_hasDerivAt (c : Bool) (u z : ℂ) (hu : u ≠ 0) :
    HasDerivAt (fun w => if c then r w/z else r w*z) (channelUJac c u z) u := by
  cases c
  · simpa only [channelUJac,Bool.false_eq_true,ite_false] using (r_hasDerivAt u hu).mul_const z
  · simpa only [channelUJac,ite_true] using (r_hasDerivAt u hu).div_const z

theorem channelZ_hasDerivAt (c : Bool) (u z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w => if c then r u/w else r u*w) (channelZJac c u z) z := by
  cases c
  · simpa only [channelZJac,Bool.false_eq_true,ite_false,mul_one,id_eq] using (hasDerivAt_id z).const_mul (r u)
  · simpa only [channelZJac,ite_true,zero_mul,zero_sub,mul_one,Pi.div_def,id_eq] using
      (hasDerivAt_const z (r u)).div (hasDerivAt_id z) hz

theorem channel_gradient_change (f : Flux) (c : Bool) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hr : r u ≠ 0) :
    let v := if c then r u/z else r u*z
    deriv (fun w => D f w z) u = deriv (fun w => channelHamiltonian f c (w,v)) u+
      channelUJac c u z*deriv (fun w => channelHamiltonian f c (u,w)) v ∧
    deriv (D f u) z = channelZJac c u z*deriv (fun w => channelHamiltonian f c (u,w)) v := by
  dsimp only
  have hv : (if c then r u/z else r u*z) ≠ 0 := by
    cases c
    · exact mul_ne_zero hr hz
    · exact div_ne_zero hr hz
  have hH := (channelHamiltonian_analytic f c (u,if c then r u/z else r u*z) hu hv).differentiableAt
  have hL := bivariate_chain_complex (channelHamiltonian f c) (fun w => w)
    (fun w => if c then r w/z else r w*z) 1 (channelUJac c u z) u hH
    (hasDerivAt_id u) (channelU_hasDerivAt c u z hu)
  have hD : AnalyticAt ℂ (fun w : ℂ => D f w z) u :=
    D_pullback_analytic_complex f analyticAt_id analyticAt_const hu hz
  have hmatchU : (fun w => channelHamiltonian f c (w,if c then r w/z else r w*z)) =ᶠ[𝓝 u]
      (fun w => D f w z) := by
    filter_upwards [(r_hasDerivAt u hu).continuousAt.eventually_ne hr] with w hw
    exact channelHamiltonian_torus f c w z hz hw
  have hEqU := (hL.congr_of_eventuallyEq hmatchU.symm).unique hD.differentiableAt.hasDerivAt
  have hLZ := bivariate_chain_complex (channelHamiltonian f c) (fun _ => u)
    (fun w => if c then r u/w else r u*w) 0 (channelZJac c u z) z hH
    (hasDerivAt_const z u) (channelZ_hasDerivAt c u z hz)
  have hmatchZ : (fun w => channelHamiltonian f c (u,if c then r u/w else r u*w)) =ᶠ[𝓝 z]
      (D f u) := (eventually_ne_nhds hz).mono fun w hw => channelHamiltonian_torus f c u w hw hr
  have hEqZ := (hLZ.congr_of_eventuallyEq hmatchZ.symm).unique
    (StopProofs.D_z_analytic f u z hz).differentiableAt.hasDerivAt
  exact ⟨by simpa only [one_mul] using hEqU.symm,by simpa only [zero_mul,zero_add] using hEqZ.symm⟩

theorem channelVelocity_eq (f : Flux) (c : Bool) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    let a := if c then -Complex.I/(4*f.q) else Complex.I/(4*f.q)
    channelVelocity f c (u,v) =
      (a*u*v*deriv (fun w => channelHamiltonian f c (u,w)) v,
       -a*u*v*deriv (fun w => channelHamiltonian f c (w,v)) u) := by
  exact hamiltonianField_partials _ _ (u,v) (channelHamiltonian_analytic f c (u,v) hu hv).differentiableAt

theorem channelVelocity_torus_change (f : Flux) (c : Bool) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hr : r u ≠ 0) :
    (channelVelocity f c (torusChannelCoord c u z)).1 = (torusVelocity f (u,z)).1 ∧
    (channelVelocity f c (torusChannelCoord c u z)).2 =
      channelUJac c u z*(torusVelocity f (u,z)).1+channelZJac c u z*(torusVelocity f (u,z)).2 := by
  have hv : (if c then r u/z else r u*z) ≠ 0 := by
    cases c
    · exact mul_ne_zero hr hz
    · exact div_ne_zero hr hz
  have hG := channel_gradient_change f c u z hu hz hr
  unfold torusChannelCoord
  rw [channelVelocity_eq f c u _ hu hv,torusVelocity_eq f u z hu hz,hG.1,hG.2]
  generalize deriv (fun w => channelHamiltonian f c (w,if c then r u/z else r u*z)) u = U
  generalize deriv (fun w => channelHamiltonian f c (u,w)) (if c then r u/z else r u*z) = Z
  cases c <;> simp only [channelUJac,channelZJac,Bool.false_eq_true,ite_false,ite_true]
    <;> constructor <;> field_simp [hu,hz] <;> ring

end HarperSquare.ProveFlow
