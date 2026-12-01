import HarperSquare.ProveWalk.HamiltonianTime
import HarperSquare.ProveWalk.RateODEUniqueness
import HarperSquare.PreprintCircuit

/-! Example 7.4, first paragraph: the computed coefficient of
dx wedge dτ determines the actual elapsed-time parametrisation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint ProveWalk

theorem area_determines_velocity (f : Flux) (p X Y : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hX : levelDifferential f p X=1) (hY : levelDifferential f p Y=0) :
    Y=elapsedArea f p X Y • flowVelocity f p := by
  rw [← hamiltonianVelocity_eq_flow f p hp]
  have hn : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  rw [linearTime_pair_apply] at hX hY
  apply Prod.ext
  · change Y.1=elapsedArea f p X Y*(hamiltonianVelocity (f.q:ℂ) p (levelDifferential f p)).1
    dsimp [elapsedArea,hamiltonianVelocity]
    field_simp [hp.1,hp.2,hn]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -Y.1*hX+X.1*hY
  · change Y.2=elapsedArea f p X Y*(hamiltonianVelocity (f.q:ℂ) p (levelDifferential f p)).2
    dsimp [elapsedArea,hamiltonianVelocity]
    field_simp [hp.1,hp.2,hn]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -Y.2*hX+X.2*hY

theorem real_level_derivative (f : Flux) (Q : ℝ → TimePair) (t : ℝ)
    (hp : (Q t).1 ≠ 0 ∧ (Q t).2 ≠ 0) (X : TimePair) (hQ : HasDerivAt Q X t)
    (a : ℂ) (hD : HasDerivAt (fun s => D f (Q s).1 (Q s).2) (4*a) t) :
    levelDifferential f (Q t) X=a := by
  have ha := StopProofs.D_joint_differentiable f (Q t).1 (Q t).2 hp.1 hp.2
  have hd := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hQ
  have he := hd.unique hD
  change (1/4:ℂ)*(fderiv ℂ (fun p : TimePair => D f p.1 p.2) (Q t) X)=a
  change fderiv ℂ (fun p : TimePair => D f p.1 p.2) (Q t) X=4*a at he
  rw [he]
  ring

/-- Global assembly of the ordinary local uniqueness used to identify
the explicit circle after choosing the matching turning point. -/
theorem real_rate_unique (V : TimePair → TimePair) (r : ℝ → ℂ)
    (F G : ℝ → TimePair) (hr : Continuous r)
    (hF : ∀ t, HasDerivAt F (r t • V (F t)) t)
    (hG : ∀ t, HasDerivAt G (r t • V (G t)) t)
    (hV : ∀ t, AnalyticAt ℂ V (F t)) (he0 : F 0=G 0) : F=G := by
  let S : Set ℝ := {t | F t=G t}
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hclosed : IsClosed S := isClosed_eq hFc hGc
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact analytic_rate_ode_unique V r F G t (hV t) hr.continuousAt
      (hF t).continuousAt (hG t).continuousAt
      (Eventually.of_forall hF) (Eventually.of_forall hG) ht
  have hall : S=univ := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ ⟨0,he0⟩
  funext t
  exact show t∈S from hall ▸ mem_univ t

end HarperSquare.PoissonSteps
