import HarperSquare.ProveFlow.Channels
import HarperSquare.ProveFlow.Boundary
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! The finite-fiber argument at the end of Proposition 7.2, Step 3: at fixed u a nonzero level has finitely many z. -/
noncomputable section
open Matrix Polynomial Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

theorem polyOrdered_top_two (A : ℕ → Mat₂ (Polynomial ℂ)) (E : Mat₂ ℂ)
    (hdeg : ∀ k i j, (A k i j).natDegree ≤ 2)
    (htop : ∀ k i j, (A k i j).coeff 2 = E i j) (n : ℕ) :
    (∀ i j, (polyOrdered A n i j).natDegree ≤ 2*n) ∧
    (∀ i j, (polyOrdered A n i j).coeff (2*n) = (E^n) i j) := by
  induction n with
  | zero =>
    constructor
    · intro i j; by_cases h : i=j <;> simp [polyOrdered,Matrix.one_apply,h]
    · intro i j; by_cases h : i=j <;> simp [polyOrdered,Matrix.one_apply,h]
  | succ n ih =>
    constructor
    · intro i j
      simp only [polyOrdered,Matrix.mul_apply,Fin.sum_univ_two]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by have := hdeg n i 0; have := ih.1 0 j; omega))
        (Polynomial.natDegree_mul_le.trans (by have := hdeg n i 1; have := ih.1 1 j; omega)))
    · intro i j
      simp only [polyOrdered,Matrix.mul_apply,Fin.sum_univ_two,Polynomial.coeff_add]
      rw [show 2*(n+1)=2+2*n by omega,
        Polynomial.coeff_mul_add_eq_of_natDegree_le (hdeg n i 0) (ih.1 0 j),
        Polynomial.coeff_mul_add_eq_of_natDegree_le (hdeg n i 1) (ih.1 1 j),
        htop,htop,ih.2,ih.2]
      simp only [pow_succ',Matrix.mul_apply,Fin.sum_univ_two]

def zClearedRow (f : Flux) (u : ℂ) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  !![C (r u),C (u+omega f^j/u)*X;C (u+(omega f^j)⁻¹/u)*X,C (r u)*X^2]

theorem zClearedRow_eval (f : Flux) (u z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    (zClearedRow f u j).map (Polynomial.evalRingHom z) = z • Frow f u z (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [zClearedRow,Frow,rowOver,r,div_eq_mul_inv] <;> field_simp [hz] <;> ring

theorem zClearedTrace_eval (f : Flux) (u z : ℂ) (hz : z ≠ 0) :
    (polyOrdered (zClearedRow f u) f.q).trace.eval z = z^f.q*D f u z := by
  have he : (polyOrdered (zClearedRow f u) f.q).map (Polynomial.evalRingHom z) =
      z^f.q • transfer f u z (-1) := by
    rw [polyOrdered_eval]
    have hrows : (fun j => (zClearedRow f u j).map (Polynomial.evalRingHom z)) =
        (fun j => z • Frow f u z (-1) j) := funext (zClearedRow_eval f u z hz)
    rw [hrows,ordered_const_smul]
    rfl
  have ht := congrArg Matrix.trace he
  rw [← AddMonoidHom.map_trace (Polynomial.evalRingHom z)] at ht
  simpa only [Polynomial.coe_evalRingHom,Matrix.trace_smul,smul_eq_mul,D] using ht

theorem zClearedTrace_top (f : Flux) (u : ℂ) :
    (polyOrdered (zClearedRow f u) f.q).trace.coeff (2*f.q) = (r u)^f.q := by
  let E : Mat₂ ℂ := !![0,0;0,r u]
  have hd (j : ℕ) (a b : Fin 2) : (zClearedRow f u j a b).natDegree ≤ 2 := by
    fin_cases a <;> fin_cases b
    · change (C (r u)).natDegree ≤ 2
      simp
    · change (C (u+omega f^j/u)*X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change (C (u+(omega f^j)⁻¹/u)*X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change (C (r u)*X^2).natDegree ≤ 2
      exact Polynomial.natDegree_C_mul_X_pow_le _ _
  have hc (j : ℕ) (a b : Fin 2) : (zClearedRow f u j a b).coeff 2 = E a b := by
    fin_cases a <;> fin_cases b <;> simp [zClearedRow,E]
  have hlead := (polyOrdered_top_two _ E hd hc f.q).2
  have he : (polyOrdered (zClearedRow f u) f.q).trace.coeff (2*f.q) = (E^f.q).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Polynomial.coeff_add,hlead]
  rw [he]
  let P : Mat₂ ℂ := !![0,0;0,1]
  have hEP : E = r u • P := by ext a b; fin_cases a <;> fin_cases b <;> simp [E,P]
  have hP : IsIdempotentElem P := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hEP,_root_.smul_pow,hP.pow_eq f.q_pos.ne',Matrix.trace_smul]
  simp [P,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]

theorem zero_r_trace (f : Flux) (u z : ℂ) (hr : r u = 0) : D f u z = 0 := by
  have hrow : Frow f u z (-1) 0 = 0 := by
    change u+u⁻¹=0 at hr
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Frow,rowOver,div_eq_mul_inv,hr]
  rw [D,transfer,ordered_zero_first _ hrow f.q f.q_pos]
  simp

theorem nonzero_level_finite_z (f : Flux) (u c : ℂ) (hc : c ≠ 0) :
    {z : ℂ | z ≠ 0 ∧ D f u z = c}.Finite := by
  by_cases hr : r u = 0
  · apply (finite_empty : (∅ : Set ℂ).Finite).subset
    intro z hz
    exact (hc (hz.2.symm.trans (zero_r_trace f u z hr))).elim
  · let Q : Polynomial ℂ := (polyOrdered (zClearedRow f u) f.q).trace-C c*X^f.q
    have hcoeff : Q.coeff (2*f.q) = (r u)^f.q := by
      simp only [Q,Polynomial.coeff_sub,zClearedTrace_top,Polynomial.coeff_C_mul_X_pow,
        if_neg (show 2*f.q ≠ f.q by have := f.q_pos; omega),sub_zero]
    have hQ : Q ≠ 0 := by
      intro h
      have := hcoeff
      rw [h,Polynomial.coeff_zero] at this
      exact pow_ne_zero _ hr this.symm
    apply (Polynomial.finite_setOfPred_isRoot hQ).subset
    intro z hz
    change Q.IsRoot z
    rw [Polynomial.IsRoot.def]
    simp only [Q,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,zClearedTrace_eval f u z hz.1,hz.2]
    ring




/-- A meromorphic germ taking only finitely many values is constant. -/
theorem meromorphic_finite_germ_constant (z : ℂ → ℂ) (hz : MeromorphicAt z 0)
    (S : Set ℂ) (hS : S.Finite)
    (hmem : ∀ᶠ t in 𝓝[≠] (0:ℂ), z t ∈ S) :
    ∃ b : ℂ, z =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => b) := by
  have hf : ∃ᶠ t in 𝓝[≠] (0:ℂ), ∃ b ∈ S, z t = b :=
    (hmem.mono fun t ht => ⟨z t,ht,rfl⟩).frequently
  obtain ⟨b,hb,he⟩ := hS.frequently_exists.mp hf
  exact ⟨b,(hz.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).mp he⟩

end HarperSquare.ProveFlow

