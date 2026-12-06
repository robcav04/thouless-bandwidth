import HarperSquare.Interfaces
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Proposition 7.1, signed physical branches before assigning cyclic ranks. -/
noncomputable section
set_option autoImplicit false
open scoped Topology Matrix.Norms.Elementwise
open Filter Set Polynomial Matrix
namespace HarperSquare.ProveCircuit

lemma tick_root_residual_analytic (f : Flux) (t : ℝ) (z : ℝ → ℂ) (k : ℝ)
    (hz : AnalyticAt ℝ z k) :
    AnalyticAt ℝ (fun s => (tiedTick f s t).charpoly.eval (z s)) k := by
  have hW : AnalyticAt ℝ (fun s : ℝ => tiedTick f s t) k :=
    StopProofs.tick_joint_analytic f analyticAt_const analyticAt_const analyticAt_id
  have hA : AnalyticAt ℝ (fun s => z s • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) - tiedTick f s t) k :=
    (hz.smul analyticAt_const).sub hW
  simpa only [Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using
    StopProofs.matrix_det_analytic hA

/-- The negative branches in Proposition 7.1 are the reflected positive branches.
The identity at a stop follows by continuity from the punctured neighbourhood. -/
lemma reflected_physical_root (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) :
    (tiedTick f k t).charpoly.eval (-C.z j (-k)) = 0 := by
  have ha : AnalyticAt ℝ (fun s => -C.z j (-s)) k :=
    ((C.analytic_z j (-k)).comp (analyticAt_id.neg)).neg
  have he : (fun s => (tiedTick f s t).charpoly.eval (-C.z j (-s))) =ᶠ[𝓝[≠] k] (fun _ => 0) := by
    filter_upwards [StopProofs.running_punctured k] with s hs
    have hs' : Real.sin (-s) ≠ 0 := by simpa using hs
    have hr : C.z j (-s) ∈ tickRoots f (-s) t := by
      simpa only [tickRoots, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using C.root j (-s)
    have h := prop7_tick_root_reflection f (-s) t hs' ht _ hr
    simpa only [neg_neg, tickRoots, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using h
  exact Filter.EventuallyEq.eq_of_nhds (StopProofs.continuous_germ_of_punctured _ _ k
    (tick_root_residual_analytic f t _ k ha).continuousAt continuousAt_const he)

structure SignedBranches (f : Flux) (t : ℝ) where
  z : (Bool × Fin f.q) → ℝ → ℂ
  /-- Signed time slope dτ/dk. Its nonzero reciprocal is dk/dτ. -/
  speed : (Bool × Fin f.q) → ℝ → ℝ
  analytic_z : ∀ j k, AnalyticAt ℝ (z j) k
  analytic_speed : ∀ j k, AnalyticAt ℝ (speed j) k
  unit : ∀ j k, ‖z j k‖ = 1
  nonzero : ∀ j k, speed j k ≠ 0
  sign : ∀ b j k, 0 < speed (b,j) k ↔ b = true
  root : ∀ j k, (tiedTick f k t).charpoly.eval (z j k) = 0
  running : ∀ j k, Real.sin k ≠ 0 → speed j k = elapsedSlope f k (z j k)
  distinct : ∀ k, Real.sin k ≠ 0 → Function.Injective (fun j => z j k)
  exhaustive : ∀ k, Real.sin k ≠ 0 → tickRoots f k t = Finset.univ.image (fun j => z j k)
  density : ∀ k, R f k t = (∑ j, |speed j k|)/2
  monodromy : Equiv.Perm (Bool × Fin f.q)
  turn_z : ∀ j k, z j (k+2*Real.pi) = z (monodromy j) k
  turn_speed : ∀ j k, speed j (k+2*Real.pi) = speed (monodromy j) k

/-- Assemble both orientations, preserving the nonzero signed time through stops.
This is the sign-preservation step in the final paragraph of Proposition 7.1. -/
lemma signed_physical_branches (f : Flux) (t : ℝ) (ht : |t| < 4) :
    Nonempty (SignedBranches f t) := by
  classical
  obtain ⟨C⟩ := prop7_increasing_branches f t ht
  let z : (Bool × Fin f.q) → ℝ → ℂ := fun j k =>
    if j.1 then C.z j.2 k else -C.z j.2 (-k)
  let speed : (Bool × Fin f.q) → ℝ → ℝ := fun j k =>
    if j.1 then C.speed j.2 k else -C.speed j.2 (-k)
  have ha (j : Bool × Fin f.q) (k : ℝ) : AnalyticAt ℝ (z j) k := by
    rcases j with ⟨b,j⟩
    cases b
    · exact ((C.analytic_z j (-k)).comp (analyticAt_id.neg)).neg
    · exact C.analytic_z j k
  have hv (j : Bool × Fin f.q) (k : ℝ) : AnalyticAt ℝ (speed j) k := by
    rcases j with ⟨b,j⟩
    cases b
    · exact ((C.analytic_speed j (-k)).comp (analyticAt_id.neg)).neg
    · exact C.analytic_speed j k
  have hr (j : Bool × Fin f.q) (k : ℝ) :
      (tiedTick f k t).charpoly.eval (z j k) = 0 := by
    rcases j with ⟨b,j⟩
    cases b
    · exact reflected_physical_root f t ht C j k
    · exact C.root j k
  have hunit (j : Bool × Fin f.q) (k : ℝ) : ‖z j k‖ = 1 := by
    rcases j with ⟨b,j⟩
    cases b <;> simp [z, C.unit]
  have hsgn (b : Bool) (j : Fin f.q) (k : ℝ) : 0 < speed (b,j) k ↔ b = true := by
    cases b <;> simp [speed, C.positive, not_lt_of_ge (C.positive j (-k)).le]
  have hne (j : Bool × Fin f.q) (k : ℝ) : speed j k ≠ 0 := by
    rcases j with ⟨b,j⟩
    cases b <;> simp [speed, (C.positive j k).ne', (C.positive j (-k)).ne']
  have hrun (j : Bool × Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) :
      speed j k = elapsedSlope f k (z j k) := by
    rcases j with ⟨b,j⟩
    cases b
    · have hk' : Real.sin (-k) ≠ 0 := by simpa using hk
      have hz : C.z j (-k) ≠ 0 := by intro h; simpa [h] using C.unit j (-k)
      have h := prop7_elapsed_reflection f (-k) (C.z j (-k)) hz
      simpa [z, speed, C.running_speed j (-k) hk'] using h.symm
    · exact C.running_speed j k hk
  have hinj (k : ℝ) (hk : Real.sin k ≠ 0) : Function.Injective (fun j => z j k) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    change z (b,i) k = z (c,j) k at he
    have hs : speed (b,i) k = speed (c,j) k := by rw [hrun _ k hk, hrun _ k hk, he]
    have hb : b = c := by
      have hh : (b = true) ↔ (c = true) := (hsgn b i k).symm.trans (by rw [hs]; exact hsgn c j k)
      cases b <;> cases c <;> simp_all
    subst c
    cases b
    · have hk' : Real.sin (-k) ≠ 0 := by simpa using hk
      exact Prod.ext rfl (C.distinct (-k) hk' (neg_injective he))
    · exact Prod.ext rfl (C.distinct k hk he)
  have hex (k : ℝ) (hk : Real.sin k ≠ 0) :
      tickRoots f k t = Finset.univ.image (fun j => z j k) := by
    ext ζ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hζ
      have hn := prop7_running_time_nonzero f k t hk ht ζ hζ
      rcases hn.lt_or_gt with hn | hp
      · have hk' : Real.sin (-k) ≠ 0 := by simpa using hk
        have hζ' := prop7_tick_root_reflection f k t hk ht ζ hζ
        have hz : ζ ≠ 0 := by
          intro h; simpa [h] using ((prop6a_simple f k t hk ht).2 ζ hζ).1
        have hp' : 0 < elapsedSlope f (-k) (-ζ) := by rw [prop7_elapsed_reflection f k ζ hz]; linarith
        obtain ⟨j,hj⟩ := (C.exhaustive (-k) hk' (-ζ) hζ').mp hp'
        exact ⟨(false,j), by simpa [z] using congrArg Neg.neg hj.symm⟩
      · obtain ⟨j,hj⟩ := (C.exhaustive k hk ζ hζ).mp hp
        exact ⟨(true,j), hj.symm⟩
    · rintro ⟨j,rfl⟩
      simpa only [tickRoots, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using hr j k
  have hdensity (k : ℝ) : R f k t = (∑ j, |speed j k|)/2 := by
    have heven := (prop7_density_symmetries f t ht).2.1 k
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, speed, Bool.false_eq_true, ↓reduceIte, abs_neg,
      abs_of_pos (C.positive _ _), ← C.density]
    linarith
  let σ : Equiv.Perm (Bool × Fin f.q) := Equiv.prodCongr (Equiv.refl Bool) (C.monodromy)
  -- The reflected family traverses the same turn in the opposite direction.
  let σ' : Equiv.Perm (Bool × Fin f.q) :=
    { toFun := fun j => if j.1 then (true,C.monodromy j.2) else (false,C.monodromy.symm j.2)
      invFun := fun j => if j.1 then (true,C.monodromy.symm j.2) else (false,C.monodromy j.2)
      left_inv := by rintro ⟨b,j⟩; cases b <;> simp
      right_inv := by rintro ⟨b,j⟩; cases b <;> simp }
  have hturnz (j : Bool × Fin f.q) (k : ℝ) : z j (k+2*Real.pi) = z (σ' j) k := by
    rcases j with ⟨b,j⟩
    cases b
    · have h := C.turn_z (C.monodromy.symm j) (-(k+2*Real.pi))
      have he : -(k+2*Real.pi)+2*Real.pi = -k := by ring
      simpa [z, σ', he] using congrArg Neg.neg h.symm
    · exact C.turn_z j k
  have hturnv (j : Bool × Fin f.q) (k : ℝ) : speed j (k+2*Real.pi) = speed (σ' j) k := by
    rcases j with ⟨b,j⟩
    cases b
    · have h := C.turn_speed (C.monodromy.symm j) (-(k+2*Real.pi))
      have he : -(k+2*Real.pi)+2*Real.pi = -k := by ring
      simpa [speed, σ', he] using congrArg Neg.neg h.symm
    · exact C.turn_speed j k
  exact ⟨⟨z,speed,ha,hv,hunit,hne,hsgn,hr,hrun,hinj,hex,hdensity,σ',hturnz,hturnv⟩⟩

/-- The two signed orientations have zero total signed time. At a running
momentum this is the zero total phase-slope identity; continuity fills the stops. -/
lemma signed_total_time_zero (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : SignedBranches f t) (k : ℝ) : ∑ j, C.speed j k = 0 := by
  have he : (fun s => ∑ j, C.speed j s) =ᶠ[𝓝[≠] k] (fun _ => 0) := by
    filter_upwards [StopProofs.running_punctured k] with s hs
    have hsum : (∑ ζ ∈ tickRoots f s t, elapsedSlope f s ζ) = ∑ j, C.speed j s := by
      rw [C.exhaustive s hs,Finset.sum_image (by intro i _ j _ hij; exact C.distinct s hs hij)]
      exact Finset.sum_congr rfl (fun j _ => (C.running j s hs).symm)
    rw [← hsum]
    simp only [elapsedSlope,← Finset.mul_sum,prop7_zero_total_phase f s t hs ht,mul_zero]
  exact (StopProofs.continuous_germ_of_punctured _ _ k
    (Finset.analyticAt_fun_sum _ (fun j _ => C.analytic_speed j k)).continuousAt continuousAt_const he).self_of_nhds

lemma signed_positive_count (f : Flux) (t : ℝ) (C : SignedBranches f t) (k : ℝ) :
    (Finset.univ.filter (fun j => 0 < C.speed j k)).card = f.q := by
  classical
  have he : Finset.univ.filter (fun j => 0 < C.speed j k) =
      Finset.univ.image (fun j : Fin f.q => (true,j)) := by
    ext ⟨b,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,C.sign,Finset.mem_image]
    cases b <;> simp
  rw [he,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

/-- Determinant one gives product one for the complete physical spectrum,
also at a stop. This supplies the zero-sum lift rule in Proposition 7.1. -/
lemma signed_phase_product (f : Flux) (t : ℝ) (C : SignedBranches f t) (k : ℝ) :
    ∏ j, C.z j k = 1 := by
  classical
  have he : (fun s => ∏ j, C.z j s) =ᶠ[𝓝[≠] k] (fun _ => 1) := by
    filter_upwards [StopProofs.running_punctured k] with s hs
    let S := Finset.univ.image (fun j => C.z j s)
    let P := (tiedTick f s t).charpoly
    have hS : S.card = 2*f.q := by
      simp [S,Finset.card_image_of_injective _ (C.distinct s hs),Fintype.card_prod]
    have hsub : S.val ≤ P.roots := by
      apply Finset.val_le_iff_val_subset.mpr
      intro ζ hζ
      change ζ ∈ Finset.univ.image (fun j => C.z j s) at hζ
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hζ
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr (C.root j s)
    have hdeg : P.natDegree = 2*f.q := by simp [P,Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod]
    have hEq : S.val = P.roots := Multiset.eq_of_le_of_card_le hsub
      (by change P.roots.card ≤ S.card; rw [hS,← hdeg]; exact Polynomial.card_roots' P)
    have hprod : ∏ j, C.z j s = P.roots.prod := by
      rw [← hEq,Finset.prod_val]
      change (∏ j, C.z j s) = ∏ ζ ∈ Finset.univ.image (fun j => C.z j s), ζ
      symm
      apply Finset.prod_image
      intro i _ j _ hij
      exact C.distinct s hs hij
    rw [hprod,← Matrix.det_eq_prod_roots_charpoly]
    exact tick_det f _ _ _
  exact (StopProofs.continuous_germ_of_punctured _ _ k
    (Finset.analyticAt_fun_prod _ (fun j _ => C.analytic_z j k)).continuousAt continuousAt_const he).self_of_nhds

end HarperSquare.ProveCircuit

