import HarperSquare.ProveWalk.AnyDualTime
import HarperSquare.ProveWalk.NodeTimeCharts
import HarperSquare.ProveWalk.FreeSquareFlow

/-! Proposition 6.5, (6.4): use the actual analytic local
dual-time forms on the image charts. The sum does not depend on which
regular local representation of the one-site time form is chosen. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma node_flow_rates_of_duals (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hregular : levelDifferential f p ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧ a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s)))
    (τp τm : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ)
    (hdual : ∀ j, τp j (Preprint.flowVelocity freeFlux (a j p,b j p)) = 1 ∧
      τm j (Preprint.flowVelocity freeFlux (-a j p,-b j p)) = 1) :
    ∀ c : ℂ, (∑ j, (τp j (nodeDifferential (a j) (b j) p (c • Preprint.flowVelocity f p))+
      τm j (nodeDifferential (fun s => -a j s) (fun s => -b j s) p
        (c • Preprint.flowVelocity f p)))) = 2*(f.q:ℂ)*c := by
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  obtain ⟨τ,hτ,hτform⟩ := hamiltonian_dual_time (f.q:ℂ) hq p hp (levelDifferential f p) hregular
  have hτflow : τ (Preprint.flowVelocity f p) = 1 := by
    simpa only [hamiltonianVelocity_eq_flow f p hp] using hτ
  have heqp := fun j => node_wrap_level_eventual f p hp η hη a b hab j
  have heqm : ∀ j, (fun s => squareLevel (-a j s,-b j s)) =ᶠ[𝓝 p]
      (fun s => D f s.1 s.2/4) := by
    intro j
    have hn : (fun s => squareLevel (-a j s,-b j s)) =ᶠ[𝓝 p]
        (fun s => squareLevel (a j s,b j s)) :=
      Eventually.of_forall (fun s => squareLevel_both_neg (a j s) (b j s))
    exact hn.trans (heqp j)
  have hβ : ∀ j v w, wedgeTime (levelDifferential f p)
      ((τp j).comp (nodeDifferential (a j) (b j) p)) v w =
        Complex.I*logAreaVector (a j) (b j) p v w := by
    intro j v w
    have hpt : (a j p) ≠ 0 ∧ b j p ≠ 0 := ⟨(hab j).2.2.1,(hab j).2.2.2.1⟩
    have hd : τp j (hamiltonianVelocity 1 (a j p,b j p) (squareDifferential (a j p,b j p))) = 1 := by
      rw [freeFlux_velocity _ hpt]
      exact (hdual j).1
    have hf := hamiltonian_time_form_of_dual 1 one_ne_zero (a j p,b j p) hpt
      (squareDifferential (a j p,b j p)) (τp j) hd
    apply pullback_square_time_form f p hp (a j) (b j) (hab j).1 (hab j).2.1
      hpt.1 hpt.2 (heqp j) (τp j) ?_ v w
    simpa only [mul_one] using hf
  have hγ : ∀ j v w, wedgeTime (levelDifferential f p)
      ((τm j).comp (nodeDifferential (fun s => -a j s) (fun s => -b j s) p)) v w =
        Complex.I*logAreaVector (fun s => -a j s) (fun s => -b j s) p v w := by
    intro j v w
    have hpt : (-a j p) ≠ 0 ∧ (-b j p) ≠ 0 :=
      ⟨neg_ne_zero.mpr (hab j).2.2.1,neg_ne_zero.mpr (hab j).2.2.2.1⟩
    have hd : τm j (hamiltonianVelocity 1 (-a j p,-b j p) (squareDifferential (-a j p,-b j p))) = 1 := by
      rw [freeFlux_velocity _ hpt]
      exact (hdual j).2
    have hf := hamiltonian_time_form_of_dual 1 one_ne_zero (-a j p,-b j p) hpt
      (squareDifferential (-a j p,-b j p)) (τm j) hd
    apply pullback_square_time_form f p hp (fun s => -a j s) (fun s => -b j s)
      (hab j).1.neg (hab j).2.1.neg hpt.1 hpt.2 (heqm j) (τm j) ?_ v w
    simpa only [mul_one] using hf
  intro c
  have htan : levelDifferential f p (c • Preprint.flowVelocity f p) = 0 := by
    rw [map_smul,levelDifferential_flow_tangent f p hp,smul_zero]
  have hh := node_time_sum f p hp η hη a b hab (levelDifferential f p) τ
    (fun j => (τp j).comp (nodeDifferential (a j) (b j) p))
    (fun j => (τm j).comp (nodeDifferential (fun s => -a j s) (fun s => -b j s) p))
    hregular hτform hβ hγ (c • Preprint.flowVelocity f p) htan
  simpa only [LinearMap.comp_apply,map_smul,hτflow,smul_eq_mul,mul_one] using hh

end HarperSquare.ProveWalk
