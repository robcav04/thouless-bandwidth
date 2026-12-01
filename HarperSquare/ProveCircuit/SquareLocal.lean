import HarperSquare.ProveCircuit.SquareDefinitions
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- Lemma 6.4(ii): the quartic has no singular affine point when 0 < |x| < 1.
At a branch point the radical, rather than u, is a valid local coordinate. -/
lemma square_branch_regular (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (p : Patch x) (hR : p.val.2 = 0) :
    p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1 ≠ 0 := by
  have hx0 : x ≠ 0 := abs_pos.mp hx.1
  have hx1 : x^2 ≠ 1 := by
    have h : x^2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hx.2
    exact ne_of_lt h
  have hp : p.val.2^2 = quartic x p.val.1 := p.property
  rw [hR] at hp
  dsimp [quartic] at hp
  intro hB
  have hu : p.val.1 ≠ 0 := by
    intro h
    simp [h] at hp
  have hA : 1+p.val.1^2-2*(x:ℂ)^2 = 0 := by
    apply (mul_eq_zero.mp (show p.val.1*(1+p.val.1^2-2*(x:ℂ)^2) = 0 by linear_combination hB)).resolve_left hu
  have hxC : (x:ℂ)^2*((x:ℂ)^2-1) = 0 := by
    linear_combination hp/4 + (1+p.val.1^2-2*(x:ℂ)^2)*hA/4
  rcases mul_eq_zero.mp hxC with h | h
  · exact (pow_ne_zero 2 (show (x:ℂ) ≠ 0 by exact_mod_cast hx0)) h
  · exact hx1 (by exact_mod_cast (sub_eq_zero.mp h))

/-- Lemma 6.4(ii), both affine charts: the dual field never vanishes. -/
lemma square_velocity_ne_zero (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (side : Bool) (p : Patch x) : velocity x side p.val ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hR : p.val.2 = 0 := by
    cases side <;> dsimp [velocity] at h1 <;> simpa using h1
  have hB := square_branch_regular x hx p hR
  cases side <;> dsimp [velocity] at h2
  · apply hB
    linear_combination -h2
  · exact hB h2

/-- Lemma 6.4(ii): away from a branch point use ±2 du/R; at a branch
point use ±dR/(u(1+u²)-2x²u). Both are analytic ambient representatives
of the same time form on tangent vectors to the quartic. -/
lemma square_regular_time (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (side : Bool) (p : Patch x) : RegularTime x side p := by
  let B : ℂ → ℂ := fun u => u*(1+u^2)-2*(x:ℂ)^2*u
  let σ : ℂ := if side then 1 else -1
  have hσ : σ^2 = 1 := by cases side <;> norm_num [σ]
  have hv (a : Pair) : velocity x side a = (σ*a.2/2,σ*B a.1) := by
    cases side <;> dsimp [velocity, σ, B] <;> ext <;> ring
  by_cases hR : p.val.2 = 0
  · have hB : B p.val.1 ≠ 0 := square_branch_regular x hx p hR
    let U : Set Pair := {a | B a.1 ≠ 0}
    have hBa (a : Pair) : AnalyticAt ℂ (fun a : Pair => B a.1) a := by
      dsimp [B]
      exact (analyticAt_fst.mul (analyticAt_const.add (analyticAt_fst.pow 2))).sub
        (analyticAt_const.mul analyticAt_fst)
    have hBc : Continuous (fun a : Pair => B a.1) := by dsimp [B]; fun_prop
    refine ⟨U, isOpen_ne.preimage hBc, hB,
      (fun a => (σ/B a.1) • ContinuousLinearMap.snd ℂ ℂ ℂ), ?_, ?_⟩
    · intro a ha
      exact (analyticAt_const.div (hBa a) ha).smul analyticAt_const
    · intro a ha heq
      constructor
      · rw [hv]
        simp only [smul_apply, ContinuousLinearMap.coe_snd', Prod.snd, smul_eq_mul]
        field_simp [show B a.1 ≠ 0 from ha]
        exact hσ
      · intro v hvR ht
        simp only [smul_apply, ContinuousLinearMap.coe_snd', Prod.snd, smul_eq_mul]
        have ht' : a.2*v.2 = 2*B a.1*v.1 := by dsimp [B]; linear_combination ht/2
        have hs : (if side then (2:ℂ) else -2) = 2*σ := by cases side <;> norm_num [σ]
        rw [hs]
        apply (eq_div_iff hvR).2
        field_simp [show B a.1 ≠ 0 from ha]
        linear_combination σ*ht'
  · let U : Set Pair := {a | a.2 ≠ 0}
    refine ⟨U, isOpen_ne.preimage continuous_snd, hR,
      (fun a => (2*σ/a.2) • ContinuousLinearMap.fst ℂ ℂ ℂ), ?_, ?_⟩
    · intro a ha
      exact (analyticAt_const.div analyticAt_snd ha).smul analyticAt_const
    · intro a ha heq
      constructor
      · rw [hv]
        simp only [smul_apply, ContinuousLinearMap.coe_fst', Prod.fst, smul_eq_mul]
        field_simp [show a.2 ≠ 0 from ha]
        exact hσ
      · intro v hvR ht
        have hs : (if side then (2:ℂ) else -2) = 2*σ := by cases side <;> norm_num [σ]
        simp only [smul_apply, ContinuousLinearMap.coe_fst', Prod.fst, smul_eq_mul, hs]
        ring

/-- The two specified affine patches cover the concrete quotient. -/
lemma square_patches_cover (x : ℝ) (p : Curve x) :
    ∃ side a, patchMap x side a = p := by
  induction p using Quotient.inductionOn with
  | h a => exact ⟨a.1,a.2,rfl⟩

end HarperSquare.ProveCircuit




