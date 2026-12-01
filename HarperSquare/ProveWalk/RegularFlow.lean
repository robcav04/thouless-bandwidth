import HarperSquare.ProveWalk.HamiltonianTime

/-! Proposition 6.5, Step 2: at a nonzero phase derivative,
the continued Hamiltonian level is regular and its tangent vector is
determined by the first coordinate and the elapsed-time speed. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma flowVelocity_fst_Dtheta (f : Flux) (p : TimePair) :
    (Preprint.flowVelocity f p).1 = p.1*Dtheta f p.1 p.2/(4*(f.q:ℂ)) := by
  unfold Preprint.flowVelocity Dtheta
  dsimp only
  ring

lemma flow_regular_of_Dtheta (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hθ : Dtheta f p.1 p.2 ≠ 0) :
    levelDifferential f p ≠ 0 ∧ levelDifferential f p (0,1) ≠ 0 ∧
      (Preprint.flowVelocity f p).1 ≠ 0 := by
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  have hV : (Preprint.flowVelocity f p).1 ≠ 0 := by
    rw [flowVelocity_fst_Dtheta]
    exact div_ne_zero (mul_ne_zero hp.1 hθ) (mul_ne_zero (by norm_num) hq)
  have hα2 : levelDifferential f p (0,1) ≠ 0 := by
    intro he
    apply hV
    rw [← hamiltonianVelocity_eq_flow f p hp]
    simp [hamiltonianVelocity,he]
  refine ⟨?_,hα2,hV⟩
  intro he
  apply hα2
  rw [he]
  rfl

lemma tangent_vector_of_first (α : TimePair →ₗ[ℂ] ℂ) (v V : TimePair) (c : ℂ)
    (hv : α v = 0) (hV : α V = 0) (hα2 : α (0,1) ≠ 0) (hfirst : v.1 = c*V.1) :
    v = c • V := by
  have hv' : v.1*α (1,0)+v.2*α (0,1) = 0 := by rw [← linearTime_pair_apply]; exact hv
  have hV' : V.1*α (1,0)+V.2*α (0,1) = 0 := by rw [← linearTime_pair_apply]; exact hV
  apply Prod.ext
  · exact hfirst
  · change v.2 = c*V.2
    apply mul_right_cancel₀ hα2
    rw [hfirst] at hv'
    linear_combination hv'-c*hV'

lemma time_equation_first_velocity (f : Flux) (p : TimePair) (s : ℂ)
    (htime : s*Dtheta f p.1 p.2 = -(2*(f.q:ℂ))*r p.1) :
    s*(Preprint.flowVelocity f p).1 = -p.1*r p.1/2 := by
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  rw [flowVelocity_fst_Dtheta]
  calc
    _ = p.1/(4*(f.q:ℂ))*(s*Dtheta f p.1 p.2) := by ring
    _ = p.1/(4*(f.q:ℂ))*(-(2*(f.q:ℂ))*r p.1) := by rw [htime]
    _ = _ := by field_simp [hq]; ring

end HarperSquare.ProveWalk
