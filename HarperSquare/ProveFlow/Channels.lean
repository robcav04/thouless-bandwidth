import HarperSquare.Core

/-! The straight diagonal term in §7, Proposition 7.2, Step 2. -/
noncomputable section
open Matrix Polynomial
namespace HarperSquare.ProveFlow

def polyOrdered (A : ℕ → Mat₂ (Polynomial ℂ)) : ℕ → Mat₂ (Polynomial ℂ)
  | 0 => 1
  | n+1 => A n * polyOrdered A n

/-- Multiplying affine rows: the highest coefficient is the product of the
highest coefficients. This is the straight-path argument in §7, Step 2. -/
theorem polyOrdered_top (A : ℕ → Mat₂ (Polynomial ℂ)) (E : Mat₂ ℂ)
    (hdeg : ∀ k i j, (A k i j).natDegree ≤ 1)
    (htop : ∀ k i j, (A k i j).coeff 1 = E i j) (n : ℕ) :
    (∀ i j, (polyOrdered A n i j).natDegree ≤ n) ∧
    (∀ i j, (polyOrdered A n i j).coeff n = (E^n) i j) := by
  induction n with
  | zero =>
    constructor
    · intro i j
      by_cases h : i = j <;> simp [polyOrdered, Matrix.one_apply, h]
    · intro i j
      by_cases h : i = j <;> simp [polyOrdered, Matrix.one_apply, h]
  | succ n ih =>
    constructor
    · intro i j
      simp only [polyOrdered, Matrix.mul_apply, Fin.sum_univ_two]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (by have := hdeg n i 0; have := ih.1 0 j; omega))
        ((Polynomial.natDegree_mul_le).trans (by have := hdeg n i 1; have := ih.1 1 j; omega)))
    · intro i j
      simp only [polyOrdered, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add]
      rw [show n+1 = 1+n by omega,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (hdeg n i 0) (ih.1 0 j),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (hdeg n i 1) (ih.1 1 j),
        htop, htop, ih.2, ih.2]
      simp only [pow_add, pow_one, Matrix.mul_apply, Fin.sum_univ_two]

/-- Evaluation commutes with the ordered product, including its trace. -/
theorem polyOrdered_eval (A : ℕ → Mat₂ (Polynomial ℂ)) (n : ℕ) (v : ℂ) :
    (polyOrdered A n).map (Polynomial.evalRingHom v) =
      ordered (fun j => (A j).map (Polynomial.evalRingHom v)) n := by
  induction n with
  | zero => simp [polyOrdered, ordered]
  | succ n ih =>
    ext i j
    have hi (k l : Fin 2) := congrFun (congrFun ih k) l
    simp only [Matrix.map_apply] at hi
    simp only [polyOrdered, ordered, Matrix.map_apply, Matrix.mul_apply,
      Fin.sum_univ_two, map_add, map_mul]
    rw [hi, hi]

/-- The two possible straight channels, with arbitrary constant exchanges. -/
def polyChannelRow (a b : ℕ → ℂ) (c : Bool) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  if c then !![X,C (a j);C (b j),0] else !![0,C (a j);C (b j),X]

theorem polyChannel_monic (a b : ℕ → ℂ) (c : Bool) (n : ℕ) (hn : 0 < n) :
    (polyOrdered (polyChannelRow a b c) n).trace.Monic ∧
    (polyOrdered (polyChannelRow a b c) n).trace.natDegree = n := by
  let E : Mat₂ ℂ := if c then !![1,0;0,0] else !![0,0;0,1]
  have hE : IsIdempotentElem E := by
    cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [E, IsIdempotentElem, Matrix.mul_apply, Fin.sum_univ_two]
  have hd (k : ℕ) (i j : Fin 2) : (polyChannelRow a b c k i j).natDegree ≤ 1 := by
    cases c <;> fin_cases i <;> fin_cases j <;> simp [polyChannelRow]
  have hc (k : ℕ) (i j : Fin 2) : (polyChannelRow a b c k i j).coeff 1 = E i j := by
    cases c <;> fin_cases i <;> fin_cases j <;> simp [polyChannelRow, E]
  obtain ⟨hbound, hlead⟩ := polyOrdered_top _ E hd hc n
  have hb : (polyOrdered (polyChannelRow a b c) n).trace.natDegree ≤ n := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
      (Polynomial.natDegree_add_le _ _).trans (max_le (hbound 0 0) (hbound 1 1))
  have ht : (polyOrdered (polyChannelRow a b c) n).trace.coeff n = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Polynomial.coeff_add, hlead,
      hE.pow_eq hn.ne']
    cases c <;> norm_num [E]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hb ht,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hb (ht ▸ one_ne_zero)⟩

end HarperSquare.ProveFlow


