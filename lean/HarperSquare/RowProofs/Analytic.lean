import HarperSquare.RowProofs.Algebra
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Matrix
open scoped Topology
namespace HarperSquare.RowProofs

theorem row_analytic (f : Flux) (u Y ζ : ℂ) (j : ℕ) (hζ : ζ ≠ 0) (i l : Fin 2) :
    AnalyticAt ℂ (fun z => Frow f u z Y j i l) ζ := by
  fin_cases i <;> fin_cases l <;>
    simp only [Frow, rowOver, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
  · exact analyticAt_const.div analyticAt_id hζ
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const.mul analyticAt_id

theorem ordered_analytic (A : ℂ → ℕ → Mat₂ ℂ) (ζ : ℂ)
    (hA : ∀ n i j, AnalyticAt ℂ (fun z => A z n i j) ζ) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => ordered (A z) n i j) ζ := by
  induction n generalizing i j with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hA n i 0).mul (ih 0 j)).add ((hA n i 1).mul (ih 1 j))

end HarperSquare.RowProofs
