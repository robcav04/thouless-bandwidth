import HarperSquare.ProveFlow.ResolvedStopField

namespace HarperSquare.ProveFlow
open StopProofs Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The same resolved-row analytic composition as the earlier stopped proof,
now over complex parameter spaces. -/
theorem D_pullback_analytic_complex (f : Flux) {u z : E → ℂ} {p : E}
    (hu : AnalyticAt ℂ u p) (hz : AnalyticAt ℂ z p) (hun : u p ≠ 0) (hzn : z p ≠ 0) :
    AnalyticAt ℂ (fun t => D f (u t) (z t)) p := by
  have hr : AnalyticAt ℂ (fun t => r (u t)) p := hu.add (hu.inv hun)
  have hc := (hu.inv hun).prod (hz.prod (hr.mul (hz.add (hz.inv hzn))))
  have h := (resolvedTrace_analytic f ((u p)⁻¹,z p,r (u p)*(z p+(z p)⁻¹))).comp_of_eq hc rfl
  apply h.congr
  filter_upwards [hu.continuousAt.eventually_ne hun,hz.continuousAt.eventually_ne hzn] with t htu htz
  exact (D_resolvedTrace f (u t) (z t) htu htz).symm

theorem D_u_derivative_resolved (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    deriv (fun w => D f w z) u =
      -u⁻¹^2*traceV f (u⁻¹,z,r u*(z+z⁻¹))+
        (1-u⁻¹^2)*(z+z⁻¹)*traceE f (u⁻¹,z,r u*(z+z⁻¹)) := by
  let p : StopAmbient := (u⁻¹,z,r u*(z+z⁻¹))
  have hi : HasDerivAt (fun w : ℂ => w⁻¹) (-u⁻¹^2) u := by
    simpa only [inv_pow] using (hasDerivAt_inv hu)
  have hr : HasDerivAt (fun w => r w) (1-u⁻¹^2) u := by
    simpa only [r,sub_eq_add_neg,Pi.add_def,id_eq] using (hasDerivAt_id u).add hi
  have he := hr.mul_const (z+z⁻¹)
  have hh := (resolvedTrace_analytic f p).differentiableAt.hasFDerivAt.comp_hasDerivAt u
    (hi.prodMk ((hasDerivAt_const u z).prodMk he))
  have hd : HasDerivAt (fun w => resolvedTrace f (w⁻¹,z,r w*(z+z⁻¹)))
      (-u⁻¹^2*traceV f p+(1-u⁻¹^2)*(z+z⁻¹)*traceE f p) u := by
    convert hh using 1
    · funext w
      rfl
    · rw [clm_triple_apply]
      simp only [traceV,traceZ,traceE,zero_mul,add_zero]
  have hmatch : (fun w => D f w z) =ᶠ[𝓝 u]
      (fun w => resolvedTrace f (w⁻¹,z,r w*(z+z⁻¹))) :=
    (eventually_ne_nhds hu).mono fun w hw => D_resolvedTrace f w z hw hz
  exact (hd.congr_of_eventuallyEq hmatch).deriv

/-- On the overlap with the original torus chart the reciprocal stopped
coordinate has exactly the Hamiltonian velocity in Proposition 7.2. -/
theorem resolved_stop_torus_overlap (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hv : 1+u⁻¹^2 ≠ 0) :
    let p : StopAmbient := (u⁻¹,z,r u*(z+z⁻¹))
    (resolvedStopVelocity f p).1 = -u⁻¹^2*(Complex.I/(4*f.q)*u*z*deriv (D f u) z) ∧
    (resolvedStopVelocity f p).2.1 = -Complex.I/(4*f.q)*u*z*deriv (fun w => D f w z) u := by
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  have hu2 : u^2+1 ≠ 0 := by
    intro h
    apply hv
    field_simp [hu]
    linear_combination h
  constructor
  · rw [D_derivative_resolved f u z hu hz]
    dsimp only [resolvedStopVelocity]
    generalize traceZ f (u⁻¹,z,r u*(z+z⁻¹)) = A
    generalize traceE f (u⁻¹,z,r u*(z+z⁻¹)) = B
    simp only [r]
    field_simp [hu,hq] <;> ring
  · rw [D_u_derivative_resolved f u z hu hz]
    dsimp only [resolvedStopVelocity]
    generalize traceV f (u⁻¹,z,r u*(z+z⁻¹)) = A
    generalize traceE f (u⁻¹,z,r u*(z+z⁻¹)) = B
    simp only [r]
    field_simp [hu,hz,hv,hq,hu2] <;> ring

end HarperSquare.ProveFlow

