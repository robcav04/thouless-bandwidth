import HarperSquare.Clock
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
namespace HarperSquare.LayerProofs

theorem ordered_entry_analytic (A : ℂ → ℕ → Mat₂ ℂ) (a : ℂ)
    (hA : ∀ n i j, AnalyticAt ℂ (fun z => A z n i j) a) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => ordered (A z) n i j) a := by
  induction n generalizing i j with
  | zero => exact analyticAt_const
  | succ n ih =>
    change AnalyticAt ℂ (fun z => ∑ k : Fin 2, A z n i k*ordered (A z) n k j) a
    exact Finset.analyticAt_fun_sum _ (fun k hk => (hA n i k).mul (ih k j))

end HarperSquare.LayerProofs
