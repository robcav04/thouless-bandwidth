import HarperSquare.ProveWalk.AxialLaurentModel
import HarperSquare.ProveWalk.PhysicalRootSet

/-! Completion of Proposition 6.1: physical eigenmodes, infinitely
many roots z, then Laurent continuation in eta and u, including u=±i. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Matrix Polynomial Set
namespace HarperSquare.ProveWalk

lemma laurent_eval_zero_of_infinite {R : Type*} [CommRing R] (χ : R →+* ℂ)
    (l : LaurentPolynomial R) (S : Set ℂˣ) (hS : S.Infinite)
    (hl : ∀ z ∈ S, LaurentPolynomial.eval₂ χ z l = 0) :
    ∀ z : ℂˣ, LaurentPolynomial.eval₂ χ z l = 0 := by
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow l
  have hInf : ((fun z : ℂˣ => (z:ℂ)) '' S).Infinite := hS.image Units.val_injective.injOn
  have hP : p.map χ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hInf.mono
    rintro z ⟨u,hu,rfl⟩
    change (p.map χ).eval (u:ℂ) = 0
    have he := congrArg (LaurentPolynomial.eval₂ χ u) hp
    rw [map_mul,hl u hu,zero_mul,LaurentPolynomial.eval₂_toLaurent] at he
    simpa only [Polynomial.eval_map] using he
  intro z
  have hPz : LaurentPolynomial.eval₂ χ z (Polynomial.toLaurent p) = 0 := by
    rw [LaurentPolynomial.eval₂_toLaurent,← Polynomial.eval_map,hP,Polynomial.eval_zero]
  have he := congrArg (LaurentPolynomial.eval₂ χ z) hp
  rw [hPz,map_mul] at he
  have hn : LaurentPolynomial.eval₂ χ z (LaurentPolynomial.T (n:ℤ)) ≠ 0 := by
    rw [LaurentPolynomial.eval₂_T]
    exact Units.ne_zero _
  exact (mul_eq_zero.mp he.symm).resolve_right hn

def traceParameterEval (u η : ℂˣ) : TraceLaurentUE →+* ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) η

lemma traceLaurentDifference_physical_grid (f : Flux) (k : RunningHalfturn) (b : ℝ) :
    ∀ z : ℂˣ, traceLaurentEval (runningUnit k) (energyPhaseUnit b) z
      (traceLaurentDifference f) = 0 := by
  have hk := (Real.sin_pos_of_pos_of_lt_pi k.property.1 k.property.2).ne'
  apply laurent_eval_zero_of_infinite (traceParameterEval (runningUnit k) (energyPhaseUnit b))
    (traceLaurentDifference f) (physicalTickRootUnits f k.val b)
    (physicalTickRootUnits_infinite f k.val b hk)
  intro z hz
  obtain ⟨a,hroot⟩ := hz
  change traceLaurentEval (runningUnit k) (energyPhaseUnit b) z (traceLaurentDifference f) = 0
  rw [traceLaurentDifference_eval]
  have ht := landau_trace_at_physical_root f a b k.val hk z z.ne_zero hroot
  change (landauTransfer (omega f) f.q (rapidity k.val) z (phase b)).trace-
    D f (rapidity k.val) z+(phase b)^f.q+((phase b)^f.q)⁻¹ = 0
  linear_combination ht

lemma traceLaurentDifference_zero (f : Flux) : traceLaurentDifference f = 0 := by
  let χ : RunningHalfturn × ℝ → TraceLaurentUE →+* ℂ := fun i =>
    traceParameterEval (runningUnit i.1) (energyPhaseUnit i.2)
  have hsep : ∀ r : TraceLaurentUE, (∀ i, χ i r = 0) → r = 0 := by
    intro r hr
    have hsepU : ∀ c : TraceLaurentU,
        (∀ k : RunningHalfturn, LaurentPolynomial.eval₂ (RingHom.id ℂ) (runningUnit k) c = 0) → c = 0 := by
      intro c hc
      apply laurent_zero_of_infinite_evaluations c (Set.range runningUnit) runningUnit_range_infinite
      rintro u ⟨k,rfl⟩
      exact hc k
    apply laurent_zero_of_evaluation_family
      (fun k : RunningHalfturn => LaurentPolynomial.eval₂ (RingHom.id ℂ) (runningUnit k))
      hsepU r (Set.range energyPhaseUnit) phaseUnit_range_infinite
    intro k η hη
    obtain ⟨b,rfl⟩ := hη
    exact hr (k,b)
  apply laurent_zero_of_evaluation_family χ hsep (traceLaurentDifference f)
    (Set.range energyPhaseUnit) phaseUnit_range_infinite
  intro i z hz
  exact traceLaurentDifference_physical_grid f i.1 i.2 z

lemma landau_trace_complex (f : Flux) (u z η : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0) :
    (landauTransfer (omega f) f.q u z η).trace = D f u z-η^f.q-(η^f.q)⁻¹ := by
  have he := congrArg
    (traceLaurentEval (Units.mk0 u hu) (Units.mk0 η hη) (Units.mk0 z hz))
    (traceLaurentDifference_zero f)
  rw [traceLaurentDifference_eval,map_zero] at he
  change (landauTransfer (omega f) f.q u z η).trace-D f u z+η^f.q+(η^f.q)⁻¹ = 0 at he
  linear_combination he

end HarperSquare.ProveWalk
