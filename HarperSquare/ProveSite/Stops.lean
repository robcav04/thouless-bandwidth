import HarperSquare.Supplement

/-! Proposition 3.1, its increasing-branch clause, and the stopped-chart argument in Section 5:
match the increasing analytic branches to the positive stopped charts.
The finite analytic choice lemma is the formal step that identifies a
single branch throughout a neighbourhood of a stop. -/
noncomputable section
open scoped Topology
open Filter Set Matrix Polynomial
namespace HarperSquare.ProveSite

theorem positive_stopped_readout (f : Flux) (E : ℝ) (b : Bool)
    (hd : (P f).derivative.eval E ≠ 0)
    (hp : 0 < StopProofs.stopSpeed f E (StopProofs.stopSign b)) :
    StopProofs.stopSpeed f E (StopProofs.stopSign b) = rootWeight f E ∧
      (((E:ℂ)/4)/(Complex.I*StopProofs.stopSign b)).re =
        -realSign ((P f).derivative.eval E)*E/4 := by
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  constructor
  · have h := StopProofs.stopSpeed_abs f E _ (StopProofs.stopSign_cases b) hd
    rwa [abs_of_pos hp] at h
  · cases b with
    | false =>
      have hv : 0 < -(f.q:ℝ)/(P f).derivative.eval E := by
        simpa [StopProofs.stopSign, StopProofs.stopSpeed_negI f E hd] using hp
      have hn : (P f).derivative.eval E < 0 := by
        rcases hd.lt_or_gt with hn | hh
        · exact hn
        · have hh' := div_neg_of_neg_of_pos (neg_neg_of_pos hq) hh
          linarith
      have hden : Complex.I*StopProofs.stopSign false = 1 := by
        norm_num [StopProofs.stopSign]
      rw [hden, div_one]
      simp [realSign, hn, not_lt_of_ge hn.le, Complex.div_ofReal_re]
    | true =>
      have hv : 0 < (f.q:ℝ)/(P f).derivative.eval E := by
        simpa [StopProofs.stopSign, StopProofs.stopSpeed_I f E hd] using hp
      have hh : 0 < (P f).derivative.eval E := by
        rcases hd.lt_or_gt with hn | hh
        · have hh' := div_neg_of_pos_of_neg hq hn
          linarith
        · exact hh
      have hden : Complex.I*StopProofs.stopSign true = -1 := by
        norm_num [StopProofs.stopSign]
      rw [hden, div_neg, div_one]
      simp [realSign, hh, Complex.div_ofReal_re]
      ring

end HarperSquare.ProveSite
