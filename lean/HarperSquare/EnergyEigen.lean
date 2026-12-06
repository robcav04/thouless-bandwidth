import HarperSquare.EnergyAlgebra
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
noncomputable section
open Matrix Polynomial Module
namespace HarperSquare

/-- Entrywise differentiation of a polynomial matrix product. With the next
lemma it gives the adjugate identity used in the cut-path residue calculation
(Lemma 2.2, Step 1); no bandwidth theorem is used. -/
theorem pencil_derivative_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ[X]) :
    (A*B).map Polynomial.derivative = A.map Polynomial.derivative*B + A*B.map Polynomial.derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem pencil_adjugate_eigen_action {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (e : ℝ) (v : Fin n → ℝ) (hv : M.mulVec v = e • v) :
    (e • (1 : Matrix (Fin n) (Fin n) ℝ)-M).adjugate.mulVec v =
      M.charpoly.derivative.eval e • v := by
  let C := Matrix.charmatrix M
  let A := e • (1 : Matrix (Fin n) (Fin n) ℝ)-M
  have hCd : C.map Polynomial.derivative = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C]
    · simp [C, hij]
  have hdiag : (M.charpoly • (1 : Matrix (Fin n) (Fin n) ℝ[X])).map Polynomial.derivative =
      M.charpoly.derivative • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hd := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ[X] => N.map Polynomial.derivative)
    (Matrix.adjugate_mul C)
  change (C.adjugate*C).map Polynomial.derivative =
    (M.charpoly • (1 : Matrix (Fin n) (Fin n) ℝ[X])).map Polynomial.derivative at hd
  rw [pencil_derivative_mul, hCd, Matrix.mul_one, hdiag] at hd
  let ev := Polynomial.evalRingHom e
  have hCe : C.map ev = A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, A, ev]
    · simp [C, A, ev, hij]
  have hAe : C.adjugate.map ev = A.adjugate := by
    simpa only [RingHom.mapMatrix_apply, hCe] using RingHom.map_adjugate ev C
  have hde : (M.charpoly.derivative • (1 : Matrix (Fin n) (Fin n) ℝ[X])).map ev =
      M.charpoly.derivative.eval e • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [ev, hij]
  have he := congrArg ev.mapMatrix hd
  change (C.adjugate.map Polynomial.derivative*C+C.adjugate).map ev =
    (M.charpoly.derivative • (1 : Matrix (Fin n) (Fin n) ℝ[X])).map ev at he
  rw [← RingHom.mapMatrix_apply, map_add, map_mul] at he
  simp only [RingHom.mapMatrix_apply] at he
  rw [hCe, hAe, hde] at he
  have hAv : A.mulVec v = 0 := by
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
  have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N.mulVec v) he
  simpa only [add_mulVec, ← mulVec_mulVec, hAv, mulVec_zero, zero_add, smul_mulVec, one_mulVec] using h

theorem simple_eigenvectors_proportional {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (hd : M.charpoly.derivative.eval e ≠ 0) (v : Fin n → ℝ)
    (hv : M.mulVec v = e • v) (hvn : v ≠ 0)
    (u : Fin n → ℝ) (hu : M.mulVec u = e • u) : ∃ c : ℝ, c • v = u := by
  have hm : M.charpoly.rootMultiplicity e ≤ 1 := by
    by_contra hh
    have hb := (one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).mp (by omega : 1 < M.charpoly.rootMultiplicity e)
    exact hd hb.2
  let V := Module.End.eigenspace M.toLin' e
  let vv : V := ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
  have hvv : vv ≠ 0 := fun hz => hvn (congrArg Subtype.val hz)
  let : Nontrivial V := nontrivial_of_ne vv 0 hvv
  have hdim : Module.finrank ℝ V ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le M.toLin' e
    rw [Matrix.charpoly_toLin'] at h
    exact h.trans hm
  have hdim' : Module.finrank ℝ V = 1 := by
    have hp : 0 < Module.finrank ℝ V := Module.finrank_pos
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' vv hvv).mp hdim'
    (⟨u, Module.End.mem_eigenspace_iff.mpr hu⟩ : V)
  exact ⟨c, congrArg Subtype.val hc⟩

theorem symmetric_simple_adjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Mᵀ = M) (e : ℝ) (he : M.charpoly.eval e = 0)
    (hd : M.charpoly.derivative.eval e ≠ 0) (v : Fin n → ℝ)
    (hv : M.mulVec v = e • v) (hn : ∑ i, (v i)^2 = 1) (i j : Fin n) :
    (e • (1 : Matrix (Fin n) (Fin n) ℝ)-M).adjugate i j =
      M.charpoly.derivative.eval e * v i * v j := by
  let A := e • (1 : Matrix (Fin n) (Fin n) ℝ)-M
  have hdet : A.det = 0 := by
    rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at he
    exact he
  have hvn : v ≠ 0 := by intro hz; simp [hz] at hn
  have hA : Aᵀ = A := by simp [A, hM]
  have hAdj : A.adjugateᵀ = A.adjugate := by rw [Matrix.adjugate_transpose, hA]
  have hker : A * A.adjugate = 0 := by simpa [hdet] using Matrix.mul_adjugate A
  have hcol : M.mulVec (fun k => A.adjugate k j) = e • (fun k => A.adjugate k j) := by
    have hmul : M*A.adjugate = e • A.adjugate := by
      dsimp only [A] at hker
      rw [sub_mul, smul_mul, one_mul] at hker
      exact (sub_eq_zero.mp hker).symm
    funext k
    exact congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N k j) hmul
  obtain ⟨c, hc⟩ := simple_eigenvectors_proportional M e hd v hv hvn _ hcol
  have hnorm : dotProduct v v = 1 := by simpa [dotProduct, pow_two] using hn
  have hdot := congrArg (fun u : Fin n → ℝ => dotProduct v u) hc
  rw [dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hdot
  have hsym (k : Fin n) : A.adjugate k j = A.adjugate j k :=
    congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N j k) hAdj
  have heq : dotProduct v (fun k => A.adjugate k j) = A.adjugate.mulVec v j := by
    simp only [dotProduct, mulVec]
    apply Finset.sum_congr rfl
    intro k _
    rw [hsym]
    ring
  rw [heq, pencil_adjugate_eigen_action M e v hv] at hdot
  have hi := congrFun hc i
  change c*v i = A.adjugate i j at hi
  rw [← hi, hdot]
  change (M.charpoly.derivative.eval e*v j)*v i = _
  ring
end HarperSquare
