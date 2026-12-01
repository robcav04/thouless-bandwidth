import HarperSquare.EnergyAlgebra

/-! Proposition 2.1, first paragraph: expand the determinant before
combining hops which happen to occupy the same entry. This expansion
retains all five oriented choices at periods one and two as well. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Finset
namespace HarperSquare.BlockSteps

theorem determinant_oriented_expansion {n k : ℕ}
    (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (c : Fin k → ℂ) :
    (∑ a : Fin k, c a • A a).det =
      ∑ h : Fin n → Fin k, (∏ j, c (h j)) * Matrix.det (fun i j => A (h j) i j) := by
  simp only [det_apply',Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib]
  ring

def eastWinding : Fin 5 → ℤ := ![0,1,-1,0,0]
def northWinding : Fin 5 → ℤ := ![0,0,0,1,-1]

theorem oriented_step_budget (a : Fin 5) :
    |eastWinding a|+|northWinding a| ≤ 1 := by
  fin_cases a <;> norm_num [eastWinding,northWinding]

/-- A determinant term chooses exactly n entries, hence at most n hops. -/
theorem determinant_winding_budget {n : ℕ} (h : Fin n → Fin 5) :
    |∑ j, eastWinding (h j)|+|∑ j, northWinding (h j)| ≤ (n:ℤ) := by
  calc
    _ ≤ (∑ j, |eastWinding (h j)|)+(∑ j, |northWinding (h j)|) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j, (|eastWinding (h j)|+|northWinding (h j)|) :=
      (Finset.sum_add_distrib).symm
    _ ≤ ∑ _j : Fin n, (1:ℤ) := sum_le_sum (fun j _ => oriented_step_budget (h j))
    _ = n := by simp

theorem extremal_assignment {n : ℕ} (h : Fin n → Fin 5)
    (d : Fin 5 → ℤ) (a : Fin 5) (hle : ∀ b, d b ≤ 1)
    (heq : ∀ b, d b = 1 → b = a) (hs : ∑ j, d (h j) = n) :
    h = fun _ => a := by
  have hz : ∑ j, (1-d (h j)) = 0 := by simp [sum_sub_distrib,hs]
  have hn : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ 1-d (h j) := by
    intro j _; linarith [hle (h j)]
  have hall := (sum_eq_zero_iff_of_nonneg hn).mp hz
  funext j
  apply heq
  have hh := hall j (mem_univ _)
  linarith

def elementaryTwist (z w : ℂ) (a : Fin 5) : ℂ :=
  z ^ eastWinding a * w ^ northWinding a

theorem product_zpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ℂ) (hz : z ≠ 0) (a : ι → ℤ) :
    (∏ i ∈ s, z^(a i)) = z^(∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ih,zpow_add₀ hz]

/-- The two exponents in each oriented term count its net elementary hops. -/
theorem determinant_twist_expansion {n : ℕ}
    (A : Fin 5 → Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (∑ a : Fin 5, elementaryTwist z w a • A a).det =
      ∑ h : Fin n → Fin 5,
        Matrix.det (fun i j => A (h j) i j) *
          z^(∑ j, eastWinding (h j))*w^(∑ j, northWinding (h j)) := by
  rw [determinant_oriented_expansion]
  apply sum_congr rfl
  intro h _
  simp only [elementaryTwist,prod_mul_distrib,product_zpow _ z hz,
    product_zpow _ w hw]
  ring

/-- Primitive-root invariance leaves only the zero winding and the four
straight period windings within the determinant's step budget. -/
theorem five_windings (q : ℕ) (hq : 0 < q) (a b : ℤ)
    (ha : (q:ℤ) ∣ a) (hb : (q:ℤ) ∣ b) (hbudget : |a|+|b| ≤ (q:ℤ)) :
    (a = 0 ∧ b = 0) ∨ (a = q ∧ b = 0) ∨ (a = -(q:ℤ) ∧ b = 0) ∨
      (a = 0 ∧ b = q) ∨ (a = 0 ∧ b = -(q:ℤ)) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  rw [abs_mul,abs_mul,abs_of_pos hq'] at hbudget
  have hrs : |r|+|s| ≤ 1 := by
    have hh : (q:ℤ)*(|r|+|s|) ≤ (q:ℤ)*1 := by nlinarith only [hbudget]
    exact (mul_le_mul_iff_right₀ hq').mp hh
  have hr : -1 ≤ r ∧ r ≤ 1 := by
    have hh : |r| ≤ 1 := by linarith [abs_nonneg s]
    exact abs_le.mp hh
  have hs : -1 ≤ s ∧ s ≤ 1 := by
    have hh : |s| ≤ 1 := by linarith [abs_nonneg r]
    exact abs_le.mp hh
  rcases hr with ⟨hr1,hr2⟩
  rcases hs with ⟨hs1,hs2⟩
  interval_cases r <;> interval_cases s <;> norm_num at hrs <;> simp_all

end HarperSquare.BlockSteps



