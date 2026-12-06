import HarperSquare.ProveFlow.TorusCharts
import HarperSquare.ProveFlow.StoppedLocal
import HarperSquare.ProveFlow.StopZeroCharts

/-! The coordinate comparisons in Proposition 7.2, Steps 1–3. On overlaps
these are the printed Hamiltonian equations and reciprocity. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

theorem torusVelocity_eq (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    torusVelocity f (u,z) =
      (Complex.I/(4*f.q)*u*z*deriv (D f u) z,
       -Complex.I/(4*f.q)*u*z*deriv (fun w => D f w z) u) := by
  simpa only [torusVelocity,torusHamiltonian,neg_div] using
    hamiltonianField_partials (Complex.I/(4*f.q)) (torusHamiltonian f) (u,z)
      (torusHamiltonian_analytic f (u,z) hu hz).differentiableAt

theorem reciprocity_u_derivative (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    deriv (fun w => D f w (reciprocityPhase f/z)) u⁻¹ =
      u^2*deriv (fun w => D f w z) u := by
  have hδ := reciprocityPhase_ne_zero f
  have hN : AnalyticAt ℂ (fun w : ℂ => D f w (reciprocityPhase f/z)) u⁻¹ :=
    D_pullback_analytic_complex f analyticAt_id analyticAt_const (inv_ne_zero hu) (div_ne_zero hδ hz)
  have hO : AnalyticAt ℂ (fun w : ℂ => D f w z) u :=
    D_pullback_analytic_complex f analyticAt_id analyticAt_const hu hz
  have hL := hN.differentiableAt.hasDerivAt.comp u (hasDerivAt_inv hu)
  have hR := hO.differentiableAt.hasDerivAt.neg
  have hevent : (fun w => D f w⁻¹ (reciprocityPhase f/z)) =ᶠ[𝓝 u] (fun w => -D f w z) :=
    (eventually_ne_nhds hu).mono fun w hw => (prop7_reciprocity f w z hw hz).1
  have he := (hL.congr_of_eventuallyEq hevent.symm).unique hR
  generalize deriv (fun w => D f w (reciprocityPhase f/z)) u⁻¹ = A at he ⊢
  generalize deriv (fun w => D f w z) u = B at he ⊢
  field_simp [hu] at he
  linear_combination -he

theorem torusVelocity_reciprocity (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (torusVelocity f (u⁻¹,reciprocityPhase f/z)).1 = u⁻¹^2*(torusVelocity f (u,z)).1 ∧
    (torusVelocity f (u⁻¹,reciprocityPhase f/z)).2 =
      reciprocityPhase f*z⁻¹^2*(torusVelocity f (u,z)).2 := by
  have hδ := reciprocityPhase_ne_zero f
  have hphase := prop7_flip_phase_gradient f u z hu hz
  unfold Dtheta at hphase
  have hZ : (reciprocityPhase f/z)*deriv (D f u⁻¹) (reciprocityPhase f/z) = z*deriv (D f u) z := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    convert hphase using 1 <;> ring
  rw [torusVelocity_eq f u⁻¹ (reciprocityPhase f/z) (inv_ne_zero hu) (div_ne_zero hδ hz),
    torusVelocity_eq f u z hu hz]
  constructor
  · change Complex.I/(4*f.q)*u⁻¹*(reciprocityPhase f/z)*deriv (D f u⁻¹) (reciprocityPhase f/z) = _
    calc
      _ = Complex.I/(4*f.q)*u⁻¹*((reciprocityPhase f/z)*deriv (D f u⁻¹) (reciprocityPhase f/z)) := by ring
      _ = Complex.I/(4*f.q)*u⁻¹*(z*deriv (D f u) z) := by rw [hZ]
      _ = _ := by
        generalize deriv (D f u) z = A
        field_simp [hu] <;> ring
  · change -Complex.I/(4*f.q)*u⁻¹*(reciprocityPhase f/z)*
      deriv (fun w => D f w (reciprocityPhase f/z)) u⁻¹ = _
    rw [reciprocity_u_derivative f u z hu hz]
    generalize deriv (fun w => D f w z) u = A
    field_simp [hu,hz] <;> ring

def stopInfinityTorus (q : StopAmbient) : ℂ × ℂ := (q.1⁻¹,q.2.1)
def stopZeroTorus (f : Flux) (q : StopAmbient) : ℂ × ℂ := (q.1,reciprocityPhase f/q.2.1)
def reciprocalTorus (f : Flux) (q : ℂ × ℂ) : ℂ × ℂ := (q.1⁻¹,reciprocityPhase f/q.2)

theorem stopped_velocity_torus_components (f : Flux) (q : StopAmbient) (hq : q ∈ stopAmbientDomain)
    (hvn : q.1 ≠ 0) (hF : stopConstraint q = 0) :
    (resolvedStopVelocity f q).1 = -q.1^2*(torusVelocity f (stopInfinityTorus q)).1 ∧
    (resolvedStopVelocity f q).2.1 = (torusVelocity f (stopInfinityTorus q)).2 := by
  have he := resolved_stop_constraint_energy q hq hvn hF
  have hh := resolved_stop_torus_overlap f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1
    (by simpa only [inv_inv] using hq.2)
  simp only [inv_inv,← he] at hh
  unfold stopInfinityTorus
  rw [torusVelocity_eq f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1]
  exact hh

theorem stopInfinity_path_push (f : Flux) (α : ℂ → StopAmbient) (t σ : ℂ)
    (hq : α t ∈ stopAmbientDomain) (hvn : (α t).1 ≠ 0) (hF : stopConstraint (α t) = 0)
    (hα : HasDerivAt α (σ • resolvedStopVelocity f (α t)) t) :
    HasDerivAt (fun s => stopInfinityTorus (α s))
      (σ • torusVelocity f (stopInfinityTorus (α t))) t := by
  have hV : HasDerivAt (fun s => (α s).1) (σ*(resolvedStopVelocity f (α t)).1) t :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hα
  have hZ : HasDerivAt (fun s => (α s).2.1) (σ*(resolvedStopVelocity f (α t)).2.1) t :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt.comp_hasDerivAt t hα
  have hU := hV.inv hvn
  have hh := stopped_velocity_torus_components f (α t) hq hvn hF
  have hU' : HasDerivAt (fun s => ((α s).1)⁻¹)
      (σ*(torusVelocity f (stopInfinityTorus (α t))).1) t := by
    convert hU using 1
    rw [hh.1]
    generalize (torusVelocity f (stopInfinityTorus (α t))).1 = A
    field_simp [hvn] <;> ring
  rw [hh.2] at hZ
  exact hU'.prodMk hZ

theorem reciprocal_path_push (f : Flux) (α : ℂ → ℂ × ℂ) (t σ : ℂ)
    (hu : (α t).1 ≠ 0) (hz : (α t).2 ≠ 0)
    (hα : HasDerivAt α (σ • torusVelocity f (α t)) t) :
    HasDerivAt (fun s => reciprocalTorus f (α s))
      ((-σ) • torusVelocity f (reciprocalTorus f (α t))) t := by
  have hU : HasDerivAt (fun s => (α s).1) (σ*(torusVelocity f (α t)).1) t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hZ : HasDerivAt (fun s => (α s).2) (σ*(torusVelocity f (α t)).2) t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hVel := torusVelocity_reciprocity f (α t).1 (α t).2 hu hz
  have hUi := hU.inv hu
  have hUcoef : -(σ*(torusVelocity f (α t)).1)/(α t).1^2 =
      (-σ)*(torusVelocity f (reciprocalTorus f (α t))).1 := by
    change _ = (-σ)*(torusVelocity f ((α t).1⁻¹,reciprocityPhase f/(α t).2)).1
    rw [hVel.1]
    generalize (torusVelocity f (α t)).1 = A
    field_simp [hu] <;> ring
  rw [hUcoef] at hUi
  have hZi : HasDerivAt (fun s => reciprocityPhase f/(α s).2)
      ((0*(α t).2-reciprocityPhase f*(σ*(torusVelocity f (α t)).2))/(α t).2^2) t :=
    (hasDerivAt_const t (reciprocityPhase f)).div hZ hz
  have hZcoef : (0*(α t).2-reciprocityPhase f*(σ*(torusVelocity f (α t)).2))/(α t).2^2 =
      (-σ)*(torusVelocity f (reciprocalTorus f (α t))).2 := by
    change _ = (-σ)*(torusVelocity f ((α t).1⁻¹,reciprocityPhase f/(α t).2)).2
    rw [hVel.2]
    generalize (torusVelocity f (α t)).2 = A
    field_simp [hz] <;> ring
  rw [hZcoef] at hZi
  exact hUi.prodMk hZi

theorem stopZero_path_push (f : Flux) (α : ℂ → StopAmbient) (t : ℂ)
    (hq : α t ∈ stopAmbientDomain) (hvn : (α t).1 ≠ 0) (hF : stopConstraint (α t) = 0)
    (hα : HasDerivAt α (-resolvedStopVelocity f (α t)) t) :
    HasDerivAt (fun s => stopZeroTorus f (α s)) (torusVelocity f (stopZeroTorus f (α t))) t := by
  have hα' : HasDerivAt α ((-1:ℂ) • resolvedStopVelocity f (α t)) t := by
    simpa only [neg_one_smul] using hα
  have hi := stopInfinity_path_push f α t (-1) hq hvn hF hα'
  have hr := reciprocal_path_push f (fun s => stopInfinityTorus (α s)) t (-1)
    (inv_ne_zero hvn) hq.1 hi
  simpa only [reciprocalTorus,stopInfinityTorus,stopZeroTorus,inv_inv,neg_neg,one_smul] using hr

end HarperSquare.ProveFlow
