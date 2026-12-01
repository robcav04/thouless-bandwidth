import HarperSquare.Clock
import HarperSquare.PreprintFlow
import HarperSquare.ProveWalk.ReflectionPhase
import HarperSquare.ProveWalk.FlowSubdivision
import HarperSquare.ProveCircuit.Reflection
import HarperSquare.ProveCircuit.NodeFinal

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.Preprint

def elapsedArea (f : Flux) (p v₁ v₂ : Pair) : ℂ :=
  Complex.I*f.q*(v₁.1*v₂.2-v₁.2*v₂.1)/(p.1*p.2)

/-- §7, equations preceding Proposition 7.3: each reflection conjugates
the elapsed-time area form and hence intertwines the real-time velocity. -/
theorem reflection_area_and_velocity (f : Flux) (J : Pair → Pair)
    (hJ : J = physicalReflection ∨ J = complexReflection f)
    (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    DifferentiableAt ℝ J p ∧
    (∀ v₁ v₂ : Pair,
      elapsedArea f (J p) (fderiv ℝ J p v₁) (fderiv ℝ J p v₂) =
        conj (elapsedArea f p v₁ v₂)) ∧
    fderiv ℝ J p (flowVelocity f p) = flowVelocity f (J p) := by
  -- §7: differentiate conjugation of D,
  -- substitute in iq dlog(u) ∧ dlog(z), then apply Hamilton's equations.
  exact ProveCircuit.reflection_calculus f J hJ p hp

/-- §7, definition of the odd reflection phase: existence and uniqueness
of the stated q-th root of unity, with its explicit formula from Core. -/
theorem odd_reflection_phase (f : Flux) (hq : Odd f.q) :
    zOdd f^f.q = 1 ∧ zOdd f^2 = -reciprocityPhase f ∧
    ∀ z : ℂ, z^f.q = 1 → z^2 = -reciprocityPhase f → z = zOdd f := by
  -- §7, the paragraph preceding (7.2): explicit odd-order root and uniqueness.
  exact ProveWalk.odd_reflection_phase f hq

/-- Lemma 6.4(i), arbitrary finite chart subdivision of a moving curve:
the sum of the dual-time integrals advances the global flow from start to end. -/
theorem flow_dual_time_piecewise {X : Type*} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (charts : Fin n → FlowChart X) (Φ : GlobalComplexFlow X)
    (hΦ : ∀ j p, p ∈ (charts j).source →
      (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (charts j).localFlow t p))
    (vertices : Fin (n+1) → X) (γ : Fin n → ℝ → X)
    (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1) ∧
      γ j 0 = vertices j.castSucc ∧ γ j 1 = vertices j.succ ∧
      ∀ s ∈ Icc (0:ℝ) 1, γ j s ∈ (charts j).source)
    (a : Fin n → ℝ → ℂ) (ha : ∀ j, ContinuousOn (a j) (Icc 0 1))
    (hderiv : ∀ j s, s ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun t => (charts j).coord (γ j t))
        (a j s • (charts j).field ((charts j).coord (γ j s))) s)
    (η : (j : Fin n) → (Fin (charts j).dim → ℂ) →
      ((Fin (charts j).dim → ℂ) →L[ℂ] ℂ))
    (hdual : ∀ j s, s ∈ Icc (0:ℝ) 1 →
      η j ((charts j).coord (γ j s)) ((charts j).field ((charts j).coord (γ j s))) = 1) :
    Φ.act (∑ j, ∫ s in (0:ℝ)..1, η j ((charts j).coord (γ j s))
      (a j s • (charts j).field ((charts j).coord (γ j s))))
      (vertices 0) = vertices ⟨n,Nat.lt_succ_self n⟩ := by
  -- Lemma 6.4(i): integrate dual time in each chart and concatenate advances.
  apply ProveWalk.flow_subdivision Φ n
  intro j
  have h := flow_dual_time (charts j) Φ (hΦ j) (γ j) (hγ j).1
    (hγ j).2.2.2 (a j) (ha j) (hderiv j) (η j) (hdual j)
  simpa only [(hγ j).2.1, (hγ j).2.2.1] using h

/-- Proposition 6.2: the open generic locus on which all distinct node roots
and both square-root choices are locally analytic, with multiplicity retained. -/
theorem node_charts_generic (f : Flux) :
    ∃ U : Set Pair, IsOpen U ∧ Dense U ∧
      U ⊆ {p | p.1 ≠ 0 ∧ p.2 ≠ 0} ∧
      ∀ p ∈ U, ∃ η : Fin (2*f.q-1) → Pair → ℂ, NodeCharts f p η ∧
        ∃ a b : Fin (2*f.q-1) → Pair → ℂ,
          ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
            a j p ≠ 0 ∧ b j p ≠ 0 ∧
            (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
              b j s/a j s = axialGain f s.1 s.2 (η j s)) := by
  -- Proposition 6.2: square-free
  -- factorisation over the rational coefficient field, analytic simple
  -- factor-root charts on a dense open locus, multiplicities retained,
  -- followed by the two analytic square-root choices of Proposition 6.1.
  exact ProveCircuit.node_generic f

end HarperSquare.Preprint


