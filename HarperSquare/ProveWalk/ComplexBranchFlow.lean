import HarperSquare.ProveWalk.StripTime
import HarperSquare.ProveWalk.RegularFlow
import HarperSquare.ProveWalk.ComplexRapidityDerivative

/-! Proposition 6.5, Step 2: the holomorphic branch extensions
are the actual complex Hamiltonian trajectories with their continued
elapsed-time speeds. Restricting to the displaced line preserves this rate. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

lemma branchStripInterior_open {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) : IsOpen (branchStripInterior S) := by
  change IsOpen ((Complex.re ⁻¹' Ioo (-1) (2*Real.pi+1)) ∩
    (fun w : ℂ => |w.im|) ⁻¹' Iio S.radius)
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im))

lemma BranchStrip.complex_velocity {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (w : ℂ)
    (hw : w ∈ branchStripInterior S) (him : w.im ≠ 0) :
    HasDerivAt (fun s : ℂ => (complexRapidity s,S.z j s))
      (S.speed j w • Preprint.flowVelocity f (complexRapidity w,S.z j w)) w := by
  let γ : ℂ → TimePair := fun s => (complexRapidity s,S.z j s)
  let v : TimePair := (-complexRapidity w*r (complexRapidity w)/2,deriv (S.z j) w)
  have hu := complexRapidity_ne_zero w him
  have hz := S.z_ne_zero ht j w hw
  have hp : (γ w).1 ≠ 0 ∧ (γ w).2 ≠ 0 := ⟨hu,hz⟩
  have hθ := S.complex_Dtheta_ne_zero ht j w hw him
  have hregular := flow_regular_of_Dtheta f (γ w) hp hθ
  have htime := S.complex_time_equation ht j w hw him
  have hfirst : v.1 = S.speed j w*(Preprint.flowVelocity f (γ w)).1 :=
    (time_equation_first_velocity f (γ w) (S.speed j w) htime).symm
  have hZ := S.analytic_z j w ⟨hw.1.1.le,hw.1.2.le⟩ hw.2
  have hγ : HasDerivAt γ v w :=
    (complexRapidity_hasDerivAt w him).prodMk hZ.differentiableAt.hasDerivAt
  have hD := StopProofs.D_joint_differentiable f (γ w).1 (γ w).2 hp.1 hp.2
  have hc := hD.hasFDerivAt.comp_hasDerivAt w hγ
  have hlevel : (fun s : ℂ => D f (γ s).1 (γ s).2) =ᶠ[𝓝 w] (fun _ => (4*x:ℂ)) := by
    filter_upwards [(branchStripInterior_open S).mem_nhds hw,
      Complex.continuous_im.continuousAt.eventually_ne him] with s hs hs0
    exact S.complex_level ht j s hs hs0
  have hzero := (hc.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const w (4*x:ℂ))
  have htan : levelDifferential f (γ w) v = 0 := by
    change (1/4:ℂ)*fderiv ℂ (fun p : TimePair => D f p.1 p.2) (γ w) v = 0
    rw [hzero,mul_zero]
  have he := tangent_vector_of_first (levelDifferential f (γ w)) v (Preprint.flowVelocity f (γ w))
    (S.speed j w) htan (levelDifferential_flow_tangent f (γ w) hp) hregular.2.1 hfirst
  rw [he] at hγ
  exact hγ

def shiftedSource {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (j : Fin f.q) (h k : ℝ) : TimePair :=
  (complexRapidity ((k:ℂ)+h*Complex.I),S.z j ((k:ℂ)+h*Complex.I))

lemma BranchStrip.shifted_velocity {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0) :
    HasDerivAt (shiftedSource S j h)
      (S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f (shiftedSource S j h k)) k := by
  have him : (((k:ℂ)+h*Complex.I)).im ≠ 0 := by simpa using hh
  have hγ := S.complex_velocity ht j ((k:ℂ)+h*Complex.I) hw him
  have hline : HasDerivAt (fun s : ℝ => (s:ℂ)+h*Complex.I) (1:ℂ) k :=
    Complex.ofRealCLM.hasDerivAt.add_const _
  have he := (hγ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt k hline
  change HasDerivAt (shiftedSource S j h)
    ((1:ℂ) • (S.speed j ((k:ℂ)+h*Complex.I) • Preprint.flowVelocity f (shiftedSource S j h k))) k at he
  simpa only [one_smul] using he

end HarperSquare.ProveWalk
