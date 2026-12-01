import HarperSquare.RowProofs.PhysicalFrame
import HarperSquare.RowProofs.Multiplicity

noncomputable section
open Matrix Module Polynomial
namespace HarperSquare.RowProofs

def initialChannel {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) :
    EndVector f →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := channelEnds C v 0
  map_add' v w := by
    ext i
    fin_cases i <;> simp [channelEnds,coordinate,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [channelEnds,coordinate,dotProduct,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem channel_separates {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : EndVector f) (h : ∀ n < f.q, channelEnds C v n=0) : v=0 := by
  have ht : (fun j => v (true,j))=0 := by
    apply coordinates_separate C
    intro n hn
    have hh := congrFun (h n hn) 0
    simpa [channelEnds] using hh
  have hf : (fun j => v (false,j))=0 := by
    apply coordinates_separate C
    intro n hn
    have hh := congrFun (h n hn) 1
    simpa [channelEnds] using hh
  funext ⟨e,j⟩
  cases e
  · exact congrFun hf j
  · exact congrFun ht j

theorem recurrence_zero (A : ℕ → Mat₂ ℂ) (d : ℕ → ℂ) (v : ℕ → Fin 2 → ℂ)
    (q : ℕ) (hd : ∀ n < q, d n ≠ 0)
    (hrec : ∀ n < q, d n • v (n+1)=(A n).mulVec (v n)) (h0 : v 0=0) :
    ∀ n ≤ q, v n=0 := by
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hh := hrec n (by omega)
    rw [ih (by omega),Matrix.mulVec_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (hd n (by omega))

theorem matrix2_trace_of_eigen (M : Mat₂ ℂ) (α β : ℂ) (hα : α ≠ 0)
    (x : Fin 2 → ℂ) (hx : x ≠ 0) (he : M.mulVec x=α • x) (hd : M.det=α*β) :
    M.trace=α+β := by
  have hroot : M.charpoly.eval α=0 := by
    rw [← Matrix.charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly M.toLin' α).mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩)
  rw [Matrix.charpoly_fin_two,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,hd] at hroot
  simp only [Polynomial.eval_X] at hroot
  apply (mul_left_cancel₀ hα)
  linear_combination -hroot

theorem matrix2_eigenspace_le_one (M : Mat₂ ℂ) (α β : ℂ)
    (hαβ : α ≠ β) (htr : M.trace=α+β) (hd : M.det=α*β) :
    Module.finrank ℂ (Module.End.eigenspace M.toLin' α) ≤ 1 := by
  have hp : M.charpoly=(X-C α)*(X-C β) := by
    rw [Matrix.charpoly_fin_two,htr,hd]
    simp only [map_add,map_mul]
    ring
  have hm : M.charpoly.rootMultiplicity α ≤ 1 := by
    have hh : M.charpoly.derivative.eval α ≠ 0 := by
      rw [hp]
      simpa using sub_ne_zero.mpr hαβ
    by_contra h
    exact hh ((Polynomial.one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).mp
      (by omega)).2
  have h := LinearMap.finrank_eigenspace_le M.toLin' α
  rw [Matrix.charpoly_toLin'] at h
  exact h.trans hm

theorem physical_multiplier_algebra (X N : ℂ) (hX : X ≠ 0) (hN : N ≠ 0) :
    (1+N/X)*X=X+N ∧ (1+(N/X)⁻¹)*X⁻¹=X⁻¹+N⁻¹ := by
  constructor <;> field_simp <;> ring

theorem physical_multipliers_distinct (X N : ℂ) (hX : X ≠ 0) (hN : N ≠ 0)
    (hsum : X+N ≠ 0) (hprod : X*N ≠ 1) : X+N ≠ X⁻¹+N⁻¹ := by
  intro h
  have hh : (X+N)*(X*N-1)=0 := by
    field_simp at h
    linear_combination h
  exact (mul_ne_zero hsum (sub_ne_zero.mpr hprod)) hh

end HarperSquare.RowProofs
