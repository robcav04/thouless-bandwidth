import HarperSquare.ProveWalk.FreeSquareFlow
import HarperSquare.ProveWalk.TangentTime

/-! Proposition 6.5, Steps 1--3: the one-site elapsed
time differential is independent of its local representative on a
level-tangent vector. Choose a representative pointwise; its rate
along a regular image path agrees locally with every holomorphic
time chart. No continuity of the ambient representative is assumed. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def freeLevelTime (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (p : TimePair) : TimePair →ₗ[ℂ] ℂ := by
  classical
  exact if h : (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ squareLevel p = (x:ℂ) then
    Classical.choose (square_dual_time p h.1 x hx h.2) else 0

lemma free_level_time_dual (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ)) :
    freeLevelTime x hx p (Preprint.flowVelocity freeFlux p) = 1 := by
  let τ : TimePair →ₗ[ℂ] ℂ := Classical.choose (square_dual_time p hp x hx hlevel)
  have ht : τ (hamiltonianVelocity 1 p (squareDifferential p)) = 1 :=
    (Classical.choose_spec (square_dual_time p hp x hx hlevel)).1
  have hv := congrArg (fun v : TimePair => τ v) (freeFlux_velocity p hp)
  have hflow := hv.symm.trans ht
  have hvalid : (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ squareLevel p = (x:ℂ) := ⟨hp,hlevel⟩
  simpa only [freeLevelTime,dif_pos hvalid,τ] using hflow

lemma free_dual_times_agree (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (τ σ : TimePair →ₗ[ℂ] ℂ)
    (hτ : τ (Preprint.flowVelocity freeFlux p) = 1)
    (hσ : σ (Preprint.flowVelocity freeFlux p) = 1)
    (v : TimePair) (hv : squareDifferential p v = 0) : τ v = σ v := by
  have hα : levelDifferential freeFlux p v = 0 := by
    rw [freeFlux_levelDifferential p hp]
    exact hv
  have he := level_tangent_of_dual freeFlux p hp τ v hτ hα
  have hh := congrArg σ he
  rw [map_smul,hσ,smul_eq_mul,mul_one] at hh
  exact hh.symm

lemma free_level_time_tangent_eq (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ))
    (τ : TimePair →ₗ[ℂ] ℂ) (hτ : τ (Preprint.flowVelocity freeFlux p) = 1)
    (v : TimePair) (hv : squareDifferential p v = 0) : freeLevelTime x hx p v = τ v :=
  free_dual_times_agree p hp (freeLevelTime x hx p) τ (free_level_time_dual x hx p hp hlevel) hτ v hv

def freeTimeRate (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (γ : ℝ → TimePair) (s : ℝ) : ℂ :=
  freeLevelTime x hx (γ s) (deriv γ s)

end HarperSquare.ProveWalk
