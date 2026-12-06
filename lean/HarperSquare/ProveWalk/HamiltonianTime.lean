import HarperSquare.ProveWalk.NodeTimeSum
import HarperSquare.PreprintFlow

/-! Proposition 6.5, Step 1 and (3.4): regular Hamiltonian charts
have a dual elapsed-time form, with dx wedge dτ=i*q*Omega. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma linearTime_pair_apply (L : TimePair →ₗ[ℂ] ℂ) (v : TimePair) :
    L v = v.1*L (1,0)+v.2*L (0,1) := by
  have hv : v = v.1 • ((1,0):TimePair)+v.2 • ((0,1):TimePair) := by ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  rfl

def hamiltonianVelocity (n : ℂ) (p : TimePair) (α : TimePair →ₗ[ℂ] ℂ) : TimePair :=
  (Complex.I/n*p.1*p.2*α (0,1),-Complex.I/n*p.1*p.2*α (1,0))

lemma hamiltonianVelocity_tangent (n : ℂ) (p : TimePair) (α : TimePair →ₗ[ℂ] ℂ) :
    α (hamiltonianVelocity n p α) = 0 := by
  rw [linearTime_pair_apply]
  dsimp only [hamiltonianVelocity]
  ring

/-- Choosing either nonzero Hamiltonian coordinate gives its regular
dual-time form; no totalized division by a zero velocity is used. -/
lemma hamiltonian_dual_time (n : ℂ) (hn : n ≠ 0) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (α : TimePair →ₗ[ℂ] ℂ) (hα : α ≠ 0) :
    ∃ τ : TimePair →ₗ[ℂ] ℂ, τ (hamiltonianVelocity n p α) = 1 ∧
      ∀ v w, wedgeTime α τ v w = Complex.I*n*logTwoForm p v w := by
  by_cases h2 : α (0,1) = 0
  · have h1 : α (1,0) ≠ 0 := by
      intro h1
      apply hα
      apply LinearMap.ext
      intro v
      rw [linearTime_pair_apply,h1,h2]
      simp
    let c : ℂ := -Complex.I/n*p.1*p.2*α (1,0)
    have hc : c ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn) hp.1) hp.2) h1
    let τ : TimePair →ₗ[ℂ] ℂ := c⁻¹ • LinearMap.snd ℂ ℂ ℂ
    refine ⟨τ,?_,?_⟩
    · change c⁻¹*c = 1
      exact inv_mul_cancel₀ hc
    · intro v w
      unfold wedgeTime logTwoForm
      rw [linearTime_pair_apply α v,linearTime_pair_apply α w,h2]
      dsimp [τ,c]
      field_simp [hn,hp.1,hp.2,h1,Complex.I_ne_zero]
      <;> ring_nf <;> simp [Complex.I_sq]
  · let c : ℂ := Complex.I/n*p.1*p.2*α (0,1)
    have hc : c ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (div_ne_zero Complex.I_ne_zero hn) hp.1) hp.2) h2
    let τ : TimePair →ₗ[ℂ] ℂ := c⁻¹ • LinearMap.fst ℂ ℂ ℂ
    refine ⟨τ,?_,?_⟩
    · change c⁻¹*c = 1
      exact inv_mul_cancel₀ hc
    · intro v w
      unfold wedgeTime logTwoForm
      rw [linearTime_pair_apply α v,linearTime_pair_apply α w]
      dsimp [τ,c]
      field_simp [hn,hp.1,hp.2,h2,Complex.I_ne_zero]
      <;> ring_nf <;> simp [Complex.I_sq]

def levelDifferential (f : Flux) (p : TimePair) : TimePair →ₗ[ℂ] ℂ :=
  (1/4:ℂ) • (fderiv ℂ (fun s : TimePair => D f s.1 s.2) p).toLinearMap

lemma hamiltonianVelocity_eq_flow (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    hamiltonianVelocity (f.q:ℂ) p (levelDifferential f p) = Preprint.flowVelocity f p := by
  have ha := StopProofs.D_joint_differentiable f p.1 p.2 hp.1 hp.2
  have h1 := ha.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 := ha.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simp only [Function.comp_def,id_eq] at h1 h2
  unfold hamiltonianVelocity levelDifferential Preprint.flowVelocity
  rw [h1.deriv,h2.deriv]
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt f.q_pos)
  ext <;> simp only [LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul]
  <;> field_simp [hq] <;> ring

lemma levelDifferential_flow_tangent (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    levelDifferential f p (Preprint.flowVelocity f p) = 0 := by
  rw [← hamiltonianVelocity_eq_flow f p hp]
  exact hamiltonianVelocity_tangent _ _ _

end HarperSquare.ProveWalk
