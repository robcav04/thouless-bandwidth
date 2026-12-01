import HarperSquare.ProveWalk.LevelPolynomial
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proposition 7.3 Step 1: limits of the finite cleared
transfer product retain its leading diagonal or rank-one matrix. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Matrix
namespace HarperSquare.ProveWalk

lemma complex_inv_atTop_zero : Tendsto (fun A : ℝ => (A:ℂ)⁻¹) atTop (𝓝 (0:ℂ)) := by
  have hR : Tendsto (fun A : ℝ => A⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
  have hC : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have h := hC.comp hR
  simpa only [Function.comp_def,Complex.ofReal_inv] using h
lemma ordered_entry_limit {α : Type*} (l : Filter α) (A : ℕ → α → Mat₂ ℂ) (B : ℕ → Mat₂ ℂ)
    (h : ∀ j i k, Tendsto (fun a => A j a i k) l (𝓝 (B j i k))) (n : ℕ) :
    ∀ i k, Tendsto (fun a => ordered (fun j => A j a) n i k) l (𝓝 (ordered B n i k)) := by
  induction n with
  | zero => intro i k; exact tendsto_const_nhds
  | succ n ih =>
    intro i k
    simp only [ordered,Matrix.mul_apply,Fin.sum_univ_two]
    exact ((h n i 0).mul (ih 0 k)).add ((h n i 1).mul (ih 1 k))

lemma ordered_scaled_trace (A : ℕ → Mat₂ ℂ) (c : ℂ) (n : ℕ) :
    (ordered (fun j => c • A j) n).trace = c^n*(ordered A n).trace := by
  have he := ringMatrix₂Product_smul c A n
  simp_rw [ringMatrix₂Product_eq_ordered] at he
  rw [he]
  simp only [Matrix.trace_fin_two,Matrix.smul_apply,smul_eq_mul]
  ring

lemma ordered_diagonal_trace (c : ℂ) (n : ℕ) (hn : 0 < n) :
    (ordered (fun _ => Matrix.diagonal ![(0:ℂ),c]) n).trace = c^n := by
  rw [← ringMatrix₂Product_eq_ordered,ringMatrix₂Product_const,Matrix.diagonal_pow]
  simp [Matrix.trace_fin_two,hn.ne']

def leadingRankOne (z : ℂ) : Mat₂ ℂ := !![z⁻¹,1;1,z]

lemma leadingRankOne_square (z : ℂ) (hz : z ≠ 0) :
    leadingRankOne z*leadingRankOne z = (z+z⁻¹) • leadingRankOne z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leadingRankOne,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;>
    field_simp [hz] <;> ring

lemma leadingRankOne_power (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    leadingRankOne z^(n+1) = (z+z⁻¹)^n • leadingRankOne z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Matrix.smul_mul,leadingRankOne_square z hz,smul_smul,← pow_succ]

lemma ordered_rank_one_trace (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n) :
    (ordered (fun _ => leadingRankOne z) n).trace = (z+z⁻¹)^n := by
  rw [← ringMatrix₂Product_eq_ordered,ringMatrix₂Product_const]
  cases n with
  | zero => omega
  | succ n =>
    rw [leadingRankOne_power z hz n]
    simp only [Matrix.trace_fin_two,Matrix.smul_apply,smul_eq_mul,leadingRankOne,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    ring

end HarperSquare.ProveWalk
