import HarperSquare.Core

/-! Corollary B.3, first paragraph: binomial expansion
of the free-square walk and its closed-walk coefficient. Writing
S=zeta1*zeta2 and G=zeta2/zeta1 keeps the simultaneous square-root
sign symmetry explicit: every monomial below is rational in S,G. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [CharZero K]

def freeWalkWeight (K : Type*) [Field K] (d i j : ℕ) : K :=
  (Nat.choose d i:K)*(Nat.choose d j:K)

def freeWalkMonomial (d i j : ℕ) (S G : K) : K :=
  S^((i:ℤ)-j)*G^((d:ℤ)-i-j)

lemma freeWalk_closed_iff (d i j : ℕ) :
    ((i:ℤ)-j = 0 ∧ (d:ℤ)-i-j = 0) ↔ (2*i = d ∧ 2*j = d) := by omega

lemma free_walk_closed_sum (d : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
      if 2*i = d ∧ 2*j = d then freeWalkWeight K d i j else 0) = (returnCount d:K) := by
  classical
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨n,hn⟩ := hd
    have he : d = 2*n := by omega
    rw [he]
    rw [sum_eq_single n]
    · rw [sum_eq_single n]
      · simp [freeWalkWeight,returnCount,pow_two]
      · intro j hj hjn
        rw [ite_eq_right (by omega)]
      · intro hn
        exact (hn (mem_range.mpr (by omega))).elim
    · intro i hi hin
      apply sum_eq_zero
      intro j hj
      rw [ite_eq_right (by omega)]
    · intro hn
      exact (hn (mem_range.mpr (by omega))).elim
  · have hno : ¬ Even d := by
      rintro ⟨k,hk⟩
      obtain ⟨n,hn⟩ := hd
      omega
    have hcount : returnCount d = 0 := by simp [returnCount,hno]
    rw [hcount,Nat.cast_zero]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    obtain ⟨n,hn⟩ := hd
    omega

lemma free_square_power_expansion (d : ℕ) (S G : K) (hS : S ≠ 0) (hG : G ≠ 0) :
    (S+S⁻¹+G+G⁻¹)^d =
      ∑ i ∈ range (d+1), ∑ j ∈ range (d+1),
        freeWalkWeight K d i j*freeWalkMonomial d i j S G := by
  classical
  have hfactor : S+S⁻¹+G+G⁻¹ = (S+G)*((S*G)⁻¹+1) := by
    field_simp
    <;> ring
  rw [hfactor,mul_pow,add_pow,add_pow,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hi' : i ≤ d := by have := mem_range.mp hi; omega
  have hs : ((d-i:ℕ):ℤ) = (d:ℤ)-i := by omega
  unfold freeWalkWeight freeWalkMonomial
  rw [zpow_sub₀ hS,← hs,zpow_sub₀ hG,zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast]
  simp only [one_pow,mul_one,_root_.mul_inv_rev,mul_pow,inv_pow]
  ring

end HarperSquare.ProveWalk
