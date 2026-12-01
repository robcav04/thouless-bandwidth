import HarperSquare.ProveWalk.AnyDualTime

/-! Lemma 6.4(i) and Proposition 6.5, Steps 1--2:
on a regular Hamiltonian level, a tangent vector is its dual elapsed
time multiplied by the Hamiltonian velocity. This identifies the
actual image derivatives with the reparametrized flow vectors. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma tangent_vector_of_dual (n : ℂ) (p : TimePair)
    (α τ : TimePair →ₗ[ℂ] ℂ) (v : TimePair)
    (hdual : τ (hamiltonianVelocity n p α) = 1) (htan : α v = 0) :
    v = (τ v) • hamiltonianVelocity n p α := by
  have hd := hdual
  rw [linearTime_pair_apply] at hd
  dsimp only [hamiltonianVelocity] at hd
  have hv := htan
  rw [linearTime_pair_apply] at hv
  rw [linearTime_pair_apply τ v]
  apply Prod.ext
  · change v.1 = (v.1*τ (1,0)+v.2*τ (0,1))*
      (Complex.I/n*p.1*p.2*α (0,1))
    linear_combination -v.1*hd-(Complex.I/n*p.1*p.2)*τ (0,1)*hv
  · change v.2 = (v.1*τ (1,0)+v.2*τ (0,1))*
      (-Complex.I/n*p.1*p.2*α (1,0))
    linear_combination -v.2*hd+(Complex.I/n*p.1*p.2)*τ (1,0)*hv

lemma level_tangent_of_dual (f : Flux) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (τ : TimePair →ₗ[ℂ] ℂ) (v : TimePair)
    (hdual : τ (Preprint.flowVelocity f p) = 1)
    (htan : levelDifferential f p v = 0) :
    v = (τ v) • Preprint.flowVelocity f p := by
  rw [← hamiltonianVelocity_eq_flow f p hp] at hdual ⊢
  exact tangent_vector_of_dual _ _ _ _ _ hdual htan

end HarperSquare.ProveWalk
