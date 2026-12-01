import HarperSquare.Core
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Matrix
namespace HarperSquare.StopProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
variable {x : E}

lemma matrix_analytic_iff {A : E → Matrix m n ℂ} :
    AnalyticAt ℝ A x ↔ ∀ i j, AnalyticAt ℝ (fun y => A y i j) x := by
  constructor
  · intro ha i j
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j
  · intro ha
    exact AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => ha i j))

lemma matrix_mul_analytic {A : E → Matrix m n ℂ} {B : E → Matrix n l ℂ}
    (ha : AnalyticAt ℝ A x) (hb : AnalyticAt ℝ B x) :
    AnalyticAt ℝ (fun y => A y*B y) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _ =>
    (matrix_analytic_iff.mp ha i k).mul (matrix_analytic_iff.mp hb k j))

lemma matrix_det_analytic [DecidableEq n] {A : E → Matrix n n ℂ}
    (ha : AnalyticAt ℝ A x) : AnalyticAt ℝ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ hσ
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun i _ => matrix_analytic_iff.mp ha (σ i) i)

lemma matrix_adjugate_analytic [DecidableEq n] {A : E → Matrix n n ℂ}
    (ha : AnalyticAt ℝ A x) : AnalyticAt ℝ (fun y => (A y).adjugate) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  simp only [Matrix.adjugate_apply]
  apply matrix_det_analytic
  apply matrix_analytic_iff.mpr
  intro a b
  by_cases h : a=j
  · subst a
    convert! (analyticAt_const : AnalyticAt ℝ (fun _ : E => (Pi.single i (1:ℂ) : n → ℂ) b) x) using 1
    funext y
    change Function.update (fun a b => A y a b) j (Pi.single i (1:ℂ)) j b = _
    rw [Function.update_self]
  · convert! matrix_analytic_iff.mp ha a b using 1
    funext y
    change Function.update (fun a b => A y a b) j (Pi.single i (1:ℂ)) a b = _
    rw [Function.update_of_ne h]

lemma matrix_inv_analytic [DecidableEq n] {A : E → Matrix n n ℂ}
    (ha : AnalyticAt ℝ A x) (hd : (A x).det≠0) :
    AnalyticAt ℝ (fun y => (A y)⁻¹) x := by
  apply matrix_analytic_iff.mpr
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((matrix_det_analytic ha).inv hd).mul
    (matrix_analytic_iff.mp (matrix_adjugate_analytic ha) i j)

end HarperSquare.StopProofs
