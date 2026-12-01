import HarperSquare.ProveWalk.NodeTimeCharts

/-! The one-site object used for the image paths in
Proposition 6.5 and Lemma 6.4(ii), with the actual Flux 0/1. -/
set_option autoImplicit false
noncomputable section
open Matrix
namespace HarperSquare.ProveWalk

def freeFlux : Flux where
  p := 0
  q := 1
  q_pos := by decide
  reduced := by decide
  p_lt := by decide

lemma freeFlux_D (u z : ℂ) : D freeFlux u z = hop u*hop z := by
  simp [D,transfer,ordered,Frow,rowOver,freeFlux,Matrix.trace_fin_two,hop,div_eq_mul_inv]
  ring

lemma freeFlux_levelDifferential (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    levelDifferential freeFlux p = squareDifferential p := by
  have hf : (fun s : TimePair => D freeFlux s.1 s.2) = (fun s => (4:ℂ)*squareLevel s) := by
    funext s
    rw [freeFlux_D]
    unfold squareLevel
    ring
  have hd : HasFDerivAt (fun s : TimePair => D freeFlux s.1 s.2)
      ((4:ℂ) • fderiv ℂ squareLevel p) p := by
    rw [hf]
    simpa only [Pi.smul_apply,smul_eq_mul] using!
      (squareLevel_analytic p hp).differentiableAt.hasFDerivAt.const_smul (4:ℂ)
  unfold levelDifferential
  rw [hd.fderiv]
  apply LinearMap.ext
  intro v
  change (1/4:ℂ)*(4*fderiv ℂ squareLevel p v) = fderiv ℂ squareLevel p v
  ring

lemma freeFlux_velocity (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    hamiltonianVelocity 1 p (squareDifferential p) = Preprint.flowVelocity freeFlux p := by
  have he := hamiltonianVelocity_eq_flow freeFlux p hp
  have hq : (freeFlux.q:ℂ) = 1 := by norm_num [freeFlux]
  rwa [hq,freeFlux_levelDifferential p hp] at he

lemma freeFlux_velocity_ne_zero (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (hlevel : squareLevel p = (x:ℂ)) :
    Preprint.flowVelocity freeFlux p ≠ 0 := by
  obtain ⟨τ,hτ,ht⟩ := square_dual_time p hp x hx hlevel
  rw [freeFlux_velocity p hp] at hτ
  intro hz
  rw [hz,map_zero] at hτ
  norm_num at hτ

end HarperSquare.ProveWalk
