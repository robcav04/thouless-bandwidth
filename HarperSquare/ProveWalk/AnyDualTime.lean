import HarperSquare.ProveWalk.HamiltonianTime

/-! Proposition 6.5, Step 1: the area/time identity holds
for every local dual-time form, including the analytic forms on the
image charts used for integration in Step 2. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma hamiltonian_time_form_of_dual (n : ℂ) (hn : n ≠ 0) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (α τ : TimePair →ₗ[ℂ] ℂ)
    (hdual : τ (hamiltonianVelocity n p α) = 1) :
    ∀ v w, wedgeTime α τ v w = Complex.I*n*logTwoForm p v w := by
  have hd := hdual
  rw [linearTime_pair_apply] at hd
  dsimp only [hamiltonianVelocity] at hd
  have hc : Complex.I*p.1*p.2*(α (0,1)*τ (1,0)-α (1,0)*τ (0,1)) = n := by
    calc
      _ = n*((Complex.I/n*p.1*p.2*α (0,1))*τ (1,0)+
        (-Complex.I/n*p.1*p.2*α (1,0))*τ (0,1)) := by field_simp [hn]; ring
      _ = n := by rw [hd]; ring
  have hc' : (p.1*p.2)*(α (1,0)*τ (0,1)-α (0,1)*τ (1,0)) = Complex.I*n := by
    calc
      _ = Complex.I*(Complex.I*p.1*p.2*(α (0,1)*τ (1,0)-α (1,0)*τ (0,1))) := by
        ring_nf
        simp only [Complex.I_sq]
        ring
      _ = _ := by rw [hc]
  intro v w
  unfold wedgeTime logTwoForm
  rw [linearTime_pair_apply α v,linearTime_pair_apply α w,
    linearTime_pair_apply τ v,linearTime_pair_apply τ w]
  field_simp [hp.1,hp.2]
  linear_combination (v.1*w.2-v.2*w.1)*hc'

end HarperSquare.ProveWalk
