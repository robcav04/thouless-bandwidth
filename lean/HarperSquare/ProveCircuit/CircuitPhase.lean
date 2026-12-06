import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! Continuous real phase lifts used in the ordered-rank proof of Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace HarperSquare.ProveCircuit

lemma phase_eq_iff (a b : ℝ) : phase a = phase b ↔ ∃ n : ℤ, a = b + n*(2*Real.pi) := by
  simpa only [Circle.ext_iff, Circle.coe_exp, phase] using (Circle.exp_eq_exp (x := a) (y := b))

lemma phase_lift (z : ℝ → ℂ) (hz : Continuous z) (hu : ∀ k, ‖z k‖ = 1)
    (a θ : ℝ) (hθ : phase θ = z a) :
    ∃ t : ℝ → ℝ, Continuous t ∧ t a = θ ∧ ∀ k, phase (t k) = z k := by
  have hm (k : ℝ) : z k ∈ Submonoid.unitSphere ℂ := by
    simpa [Submonoid.unitSphere, mem_sphere_iff_norm] using hu k
  let c : C(ℝ, Circle) := ⟨fun k => ⟨z k, hm k⟩, hz.subtype_mk hm⟩
  have hc : Circle.exp θ = c a := Circle.ext hθ
  obtain ⟨t,⟨ht,hproj⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c a θ hc
  refine ⟨t,t.continuous,ht,?_⟩
  intro k
  exact congrArg (fun w : Circle => (w : ℂ)) (congrFun hproj k)

lemma phase_locally_injective (a : ℝ) : Set.InjOn phase (Icc (a-Real.pi/2) (a+Real.pi/2)) := by
  intro b hb c hc he
  exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hb hc (Subtype.ext he)

/-- A real phase lift is locally the imaginary part of the normalized logarithm.
This identifies its derivative with the stopped phase slope used in Proposition 7.1. -/
lemma phase_lift_hasDerivAt (z : ℝ → ℂ) (t : ℝ → ℝ) (a : ℝ) (d : ℂ)
    (hu : ∀ k, ‖z k‖ = 1) (ht : ContinuousAt t a)
    (hp : ∀ k, phase (t k) = z k) (hd : HasDerivAt z d a) :
    HasDerivAt t ((d / z a).im) a := by
  have hz : z a ≠ 0 := by intro h; simpa [h] using hu a
  let w : ℝ → ℂ := fun k => z k / z a
  have hw : w a = 1 := div_self hz
  have hwd : HasDerivAt w (d / z a) a := hd.div_const _
  have hlog : HasDerivAt (fun k => Complex.log (w k)) (d / z a) a := by
    simpa only [hw, div_one] using hwd.clog_real (by simp [hw])
  let g : ℝ → ℝ := fun k => t a + (Complex.log (w k)).im
  have hgd : HasDerivAt g ((d / z a).im) a := by
    exact ((Complex.imCLM.hasFDerivAt).comp_hasDerivAt a hlog).const_add _
  have hg : g a = t a := by simp [g,hw]
  have hnorm (k : ℝ) : ‖w k‖ = 1 := by simp [w,norm_div,hu]
  have hwne (k : ℝ) : w k ≠ 0 := by intro h; simpa [h] using hnorm k
  have hgp (k : ℝ) : phase (g k) = z k := by
    have hre : (Complex.log (w k)).re = 0 := by rw [Complex.log_re,hnorm,Real.log_one]
    have hli : ((Complex.log (w k)).im : ℂ)*Complex.I = Complex.log (w k) := by
      apply Complex.ext <;> simp [hre]
    calc
      phase (g k) = phase (t a) * Complex.exp (Complex.log (w k)) := by
        dsimp only [g]
        rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add,hli]
        rfl
      _ = z a * w k := by rw [hp,Complex.exp_log (hwne k)]
      _ = z k := by dsimp [w]; field_simp
  have hn : Ioo (t a-Real.pi/2) (t a+Real.pi/2) ∈ 𝓝 (t a) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hgt : ∀ᶠ k in 𝓝 a, t k = g k := by
    have hgmem : ∀ᶠ k in 𝓝 a, g k ∈ Ioo (t a-Real.pi/2) (t a+Real.pi/2) := by
      apply hgd.continuousAt.eventually
      rw [hg]
      exact hn
    filter_upwards [ht.eventually hn,hgmem] with k htk hgk
    exact phase_locally_injective (t a) (Ioo_subset_Icc_self htk) (Ioo_subset_Icc_self hgk)
      ((hp k).trans (hgp k).symm)
  exact hgd.congr_of_eventuallyEq hgt

/-- The determinant-one condition makes the sum of the continuous phase lifts constant.
This is the zero-sum rule at the start of the proof of Proposition 7.1. -/
lemma phase_sum_constant {ι : Type*} [Fintype ι] (t : ι → ℝ → ℝ)
    (ht : ∀ j, Continuous (t j)) (hp : ∀ k, phase (∑ j, t j k) = 1) (a k : ℝ) :
    (∑ j, t j k) = ∑ j, t j a := by
  exact Circle.isCoveringMap_exp.const_of_comp (continuous_finsetSum _ (fun j _ => ht j))
    (fun k l => Subtype.ext ((hp k).trans (hp l).symm)) k a

end HarperSquare.ProveCircuit

