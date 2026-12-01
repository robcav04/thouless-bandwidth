import HarperSquare.ProveFlow.ResolvedEquations
import HarperSquare.ProveFlow.RootFactorization

noncomputable section
open Matrix Polynomial Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

variable {A : Type*} [TopologicalSpace A]

theorem polynomial_coeff_mul_continuous (p q : A → Polynomial ℂ)
    (hp : ∀ n, Continuous (fun a => (p a).coeff n))
    (hq : ∀ n, Continuous (fun a => (q a).coeff n)) (n : ℕ) :
    Continuous (fun a => (p a*q a).coeff n) := by
  simp_rw [Polynomial.coeff_mul]
  exact continuous_finset_sum _ (fun ij _ => (hp ij.1).mul (hq ij.2))

theorem polyOrdered_coeff_continuous (p : A → ℕ → Mat₂ (Polynomial ℂ))
    (hp : ∀ j i k n, Continuous (fun a => (p a j i k).coeff n)) (m : ℕ) :
    ∀ i k n, Continuous (fun a => (polyOrdered (p a) m i k).coeff n) := by
  induction m with
  | zero =>
    intro i k n
    simpa only [polyOrdered] using
      (continuous_const : Continuous (fun _ : A => ((1 : Mat₂ (Polynomial ℂ)) i k).coeff n))
  | succ m ih =>
    intro i k n
    simp only [polyOrdered,Matrix.mul_apply,Fin.sum_univ_two,Polynomial.coeff_add]
    exact (polynomial_coeff_mul_continuous _ _ (hp m i 0) (ih 0 k) n).add
      (polynomial_coeff_mul_continuous _ _ (hp m i 1) (ih 1 k) n)

def tickStopRow (f : Flux) (v : ℂ) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  !![C (1+v^2),C (1+omega f^j*v^2)*X;
    C (1+(omega f^j)⁻¹*v^2)*X,C (1+v^2)*X^2]

def tickStopPolynomial (f : Flux) (x : ℝ) (v : ℂ) : Polynomial ℂ :=
  (polyOrdered (tickStopRow f v) f.q).trace-C ((4*x:ℂ)*v^f.q)*X^f.q

theorem tickStopRow_eval (f : Flux) (v z : ℂ) (hv : v ≠ 0) (hz : z ≠ 0) (j : ℕ) :
    (tickStopRow f v j).map (Polynomial.evalRingHom z) =
      (v*z) • Frow f v⁻¹ z (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [tickStopRow,Frow,rowOver,r,div_eq_mul_inv] <;> field_simp [hv,hz] <;> ring

theorem tickStopPolynomial_eval (f : Flux) (x : ℝ) (v z : ℂ)
    (hv : v ≠ 0) (hz : z ≠ 0) :
    (tickStopPolynomial f x v).eval z = (v*z)^f.q*(D f v⁻¹ z-(4*x:ℂ)) := by
  have he : (polyOrdered (tickStopRow f v) f.q).map (Polynomial.evalRingHom z) =
      (v*z)^f.q • transfer f v⁻¹ z (-1) := by
    rw [polyOrdered_eval]
    have hrows : (fun j => (tickStopRow f v j).map (Polynomial.evalRingHom z)) =
        (fun j => (v*z) • Frow f v⁻¹ z (-1) j) := funext (tickStopRow_eval f v z hv hz)
    rw [hrows,ordered_const_smul]
    rfl
  have ht := congrArg Matrix.trace he
  rw [← AddMonoidHom.map_trace (Polynomial.evalRingHom z)] at ht
  simp only [Polynomial.coe_evalRingHom,Matrix.trace_smul,smul_eq_mul,D] at ht
  simp only [tickStopPolynomial,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,ht,mul_pow]
  unfold D
  ring

theorem tickStopPolynomial_degree_top (f : Flux) (x : ℝ) (v : ℂ) :
    (tickStopPolynomial f x v).natDegree ≤ 2*f.q ∧
      (tickStopPolynomial f x v).coeff (2*f.q) = (1+v^2)^f.q := by
  let E : Mat₂ ℂ := !![0,0;0,1+v^2]
  have hd (j : ℕ) (i k : Fin 2) : (tickStopRow f v j i k).natDegree ≤ 2 := by
    fin_cases i <;> fin_cases k
    · change (C (1+v^2)).natDegree ≤ 2; simp
    · change (C (1+omega f^j*v^2)*X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change (C (1+(omega f^j)⁻¹*v^2)*X).natDegree ≤ 2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · change (C (1+v^2)*X^2).natDegree ≤ 2
      exact Polynomial.natDegree_C_mul_X_pow_le _ _
  have hc (j : ℕ) (i k : Fin 2) : (tickStopRow f v j i k).coeff 2 = E i k := by
    fin_cases i <;> fin_cases k
    · change (C (1+v^2)).coeff 2 = 0
      simp only [coeff_C]; norm_num
    · change (C (1+omega f^j*v^2)*X).coeff 2 = 0
      simp only [coeff_C_mul_X]; norm_num
    · change (C (1+(omega f^j)⁻¹*v^2)*X).coeff 2 = 0
      simp only [coeff_C_mul_X]; norm_num
    · change (C (1+v^2)*X^2).coeff 2 = 1+v^2
      simp only [coeff_C_mul_X_pow,ite_true]
  have hh := polyOrdered_top_two _ E hd hc f.q
  have hdt : (polyOrdered (tickStopRow f v) f.q).trace.natDegree ≤ 2*f.q := by
    simpa only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using
      (Polynomial.natDegree_add_le _ _).trans (max_le (hh.1 0 0) (hh.1 1 1))
  constructor
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdt
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := f.q_pos; omega)))
  · have he : (polyOrdered (tickStopRow f v) f.q).trace.coeff (2*f.q) = (E^f.q).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Polynomial.coeff_add,hh.2]
    let Q : Mat₂ ℂ := !![0,0;0,1]
    have hEQ : E = (1+v^2) • Q := by ext i k; fin_cases i <;> fin_cases k <;> simp [E,Q]
    have hQ : IsIdempotentElem Q := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [Q,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [tickStopPolynomial,Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow,
      if_neg (show 2*f.q ≠ f.q by have := f.q_pos; omega),sub_zero]
    rw [he,hEQ,_root_.smul_pow,hQ.pow_eq f.q_pos.ne',Matrix.trace_smul]
    simp [Q,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]

theorem tickStopPolynomial_coeff_continuous (f : Flux) (x : ℝ) (n : ℕ) :
    Continuous (fun v => (tickStopPolynomial f x v).coeff n) := by
  have hrow (j : ℕ) (i k : Fin 2) (m : ℕ) :
      Continuous (fun v => (tickStopRow f v j i k).coeff m) := by
    fin_cases i <;> fin_cases k
    · change Continuous (fun v : ℂ => (C (1+v^2)).coeff m)
      simp only [coeff_C]; split_ifs <;> fun_prop
    · change Continuous (fun v : ℂ => (C (1+omega f^j*v^2)*X).coeff m)
      simp only [coeff_C_mul_X]; split_ifs <;> fun_prop
    · change Continuous (fun v : ℂ => (C (1+(omega f^j)⁻¹*v^2)*X).coeff m)
      simp only [coeff_C_mul_X]; split_ifs <;> fun_prop
    · change Continuous (fun v : ℂ => (C (1+v^2)*X^2).coeff m)
      simp only [coeff_C_mul_X_pow]; split_ifs <;> fun_prop
  have ht := polyOrdered_coeff_continuous _ hrow f.q
  simp only [tickStopPolynomial,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> fun_prop

def energyStopRow (f : Flux) (v z : ℂ) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  !![X+C (v*(omega f^j-1)*z),C (1+omega f^j*v^2);
    C ((omega f^j)⁻¹-1+(1-omega f^j)*z^2),C (v*(1-omega f^j)*z)]

def energyStopPolynomial (f : Flux) (x : ℝ) (v z : ℂ) : Polynomial ℂ :=
  (polyOrdered (energyStopRow f v z) f.q).trace-C (4*x:ℂ)

theorem energyStopPolynomial_eval (f : Flux) (x : ℝ) (v z E : ℂ) :
    (energyStopPolynomial f x v z).eval E = StopProofs.resolvedTrace f (v,z,E)-(4*x:ℂ) := by
  have hrow (j : ℕ) : (energyStopRow f v z j).map (Polynomial.evalRingHom E) =
      StopProofs.resolvedRow f v z E j := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [energyStopRow,StopProofs.resolvedRow]
  have he := polyOrdered_eval (energyStopRow f v z) f.q E
  simp only [hrow] at he
  have ht := congrArg Matrix.trace he
  rw [← AddMonoidHom.map_trace (Polynomial.evalRingHom E)] at ht
  simpa only [energyStopPolynomial,Polynomial.eval_sub,Polynomial.eval_C,
    Polynomial.coe_evalRingHom,StopProofs.resolvedTrace] using congrArg (fun a : ℂ => a-(4*x:ℂ)) ht

theorem energyStopPolynomial_monic (f : Flux) (x : ℝ) (v z : ℂ) :
    (energyStopPolynomial f x v z).Monic ∧ (energyStopPolynomial f x v z).natDegree ≤ f.q := by
  let E : Mat₂ ℂ := !![1,0;0,0]
  have hd (j : ℕ) (i k : Fin 2) : (energyStopRow f v z j i k).natDegree ≤ 1 := by
    fin_cases i <;> fin_cases k
    · change (X+C (v*(omega f^j-1)*z)).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (by simp only [natDegree_X,natDegree_C]; omega)
    · change (C (1+omega f^j*v^2)).natDegree ≤ 1
      simp only [natDegree_C]; omega
    · change (C ((omega f^j)⁻¹-1+(1-omega f^j)*z^2)).natDegree ≤ 1
      simp only [natDegree_C]; omega
    · change (C (v*(1-omega f^j)*z)).natDegree ≤ 1
      simp only [natDegree_C]; omega
  have hc (j : ℕ) (i k : Fin 2) : (energyStopRow f v z j i k).coeff 1 = E i k := by
    fin_cases i <;> fin_cases k
    · change (X+C (v*(omega f^j-1)*z)).coeff 1 = 1
      simp only [coeff_add,coeff_X,coeff_C]; norm_num
    · change (C (1+omega f^j*v^2)).coeff 1 = 0
      simp only [coeff_C]; norm_num
    · change (C ((omega f^j)⁻¹-1+(1-omega f^j)*z^2)).coeff 1 = 0
      simp only [coeff_C]; norm_num
    · change (C (v*(1-omega f^j)*z)).coeff 1 = 0
      simp only [coeff_C]; norm_num
  have hh := polyOrdered_top _ E hd hc f.q
  have hdt : (energyStopPolynomial f x v z).natDegree ≤ f.q := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simpa only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using
        (Polynomial.natDegree_add_le _ _).trans (max_le (hh.1 0 0) (hh.1 1 1))
    · change (C (4*x:ℂ)).natDegree ≤ f.q
      simp only [natDegree_C]; omega
  have hE : IsIdempotentElem E := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [E,Matrix.mul_apply,Fin.sum_univ_two]
  have ht : (energyStopPolynomial f x v z).coeff f.q = 1 := by
    simp only [energyStopPolynomial,Polynomial.coeff_sub,Polynomial.coeff_C,
      if_neg f.q_pos.ne',sub_zero,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
      Polynomial.coeff_add,hh.2]
    rw [hE.pow_eq f.q_pos.ne']
    simp [E]
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one f.q hdt ht,hdt⟩

theorem energyStopPolynomial_coeff_continuous (f : Flux) (x : ℝ) (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => (energyStopPolynomial f x p.1 p.2).coeff n) := by
  have hrow (j : ℕ) (i k : Fin 2) (m : ℕ) :
      Continuous (fun p : ℂ × ℂ => (energyStopRow f p.1 p.2 j i k).coeff m) := by
    fin_cases i <;> fin_cases k
    · change Continuous (fun p : ℂ × ℂ => (X+C (p.1*(omega f^j-1)*p.2)).coeff m)
      simp only [coeff_add,coeff_X,coeff_C]; split_ifs <;> fun_prop
    · change Continuous (fun p : ℂ × ℂ => (C (1+omega f^j*p.1^2)).coeff m)
      simp only [coeff_C]; split_ifs <;> fun_prop
    · change Continuous (fun p : ℂ × ℂ => (C ((omega f^j)⁻¹-1+(1-omega f^j)*p.2^2)).coeff m)
      simp only [coeff_C]; split_ifs <;> fun_prop
    · change Continuous (fun p : ℂ × ℂ => (C (p.1*(1-omega f^j)*p.2)).coeff m)
      simp only [coeff_C]; split_ifs <;> fun_prop
  have ht := polyOrdered_coeff_continuous _ hrow f.q
  simp only [energyStopPolynomial,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C]
  split_ifs <;> fun_prop

end HarperSquare.ProveFlow
