import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! Appendix A.1, Step 2: solve the diagonal torus map's kernel,
then translate that kernel by a preimage. -/
noncomputable section
namespace HarperSquare.BlockSteps

theorem phaseCircle_halfturn_ne_zero :
    ((Real.pi : ℝ) : AddCircle (2*Real.pi)) ≠ 0 := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  intro h
  apply Real.pi_ne_zero
  exact (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := 2*Real.pi) (a := Real.pi)
    (show Real.pi ∈ Set.Ico 0 (2*Real.pi) by constructor <;> linarith [Real.pi_pos])).mp h

theorem phaseCircle_two_torsion (u : AddCircle (2*Real.pi)) :
    2 • u = 0 ↔ u = 0 ∨ u = ((Real.pi : ℝ) : AddCircle (2*Real.pi)) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  constructor
  · intro hu
    obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff (p := 2*Real.pi)
      (show 0 < (2:ℕ) by decide)).mp hu
    by_cases hm0 : m = 0
    · subst m
      left
      simpa using he.symm
    · have hm1 : m = 1 := by omega
      subst m
      right
      have hcalc : (1:ℝ)/2*(2*Real.pi) = Real.pi := by ring
      simpa only [Nat.cast_one,Nat.cast_ofNat,hcalc] using he.symm
  · rintro (rfl | rfl)
    · simp
    · rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
      exact AddCircle.coe_period (p := 2*Real.pi)

theorem diagonal_torus_kernel (p : AddCircle (2*Real.pi) × AddCircle (2*Real.pi)) :
    (p.1+p.2 = 0 ∧ p.1-p.2 = 0) ↔
      p = 0 ∨ p = (((Real.pi:ℝ):AddCircle (2*Real.pi)),((Real.pi:ℝ):AddCircle (2*Real.pi))) := by
  constructor
  · rintro ⟨ha,hb⟩
    have he : p.1 = p.2 := sub_eq_zero.mp hb
    have ht : 2 • p.1 = 0 := by simpa only [two_nsmul,← he] using ha
    rcases (phaseCircle_two_torsion p.1).mp ht with h0 | hpi
    · left; exact Prod.ext h0 (he.symm.trans h0)
    · right; exact Prod.ext hpi (he.symm.trans hpi)
  · rintro (rfl | rfl)
    · simp
    · refine ⟨?_,sub_self _⟩
      exact (by simpa only [two_nsmul] using
        (phaseCircle_two_torsion ((Real.pi:ℝ):AddCircle (2*Real.pi))).mpr (Or.inr rfl))

/-- A fibre of a homomorphism is a translate of its kernel. -/
theorem fibre_of_two_point_kernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (c : A) (hc : c ≠ 0)
    (hker : ∀ x, F x = 0 ↔ x = 0 ∨ x = c) (p : A) :
    {x | F x = F p} = {p,p+c} ∧ p ≠ p+c := by
  constructor
  · ext x
    have hh : F x = F p ↔ F (x-p) = 0 := by rw [map_sub,sub_eq_zero]
    rw [Set.mem_setOf_eq,hh,hker,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_iff_eq_add.mp h |>.trans (add_comm c p))
    · rintro (h | h)
      · exact Or.inl (sub_eq_zero.mpr h)
      · right; rw [h]; abel
  · intro he
    exact hc (add_left_cancel (show p+c = p+0 by simpa using he.symm))

end HarperSquare.BlockSteps
