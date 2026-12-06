import HarperSquare.ProveResults.SamplingCoefficients

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma sampling_taylor_eq_mean (μ : Measure ℝ) (f : Flux)
    (heq : (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) =ᶠ[𝓝 0] (fun x => (M x:ℂ)))
    (d : ℕ) :
    taylor (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) d = ((taylor M d:ℝ):ℂ) := by
  calc
    _ = taylor (fun x : ℝ => (M x:ℂ)) d := by
      unfold taylor
      rw [heq.iteratedDeriv_eq]
    _ = _ := taylor_real_cast M d reference_analytic_centre.contDiffAt

lemma even_diagonal_nonzero (f : Flux) (hq : Even f.q) (n : ℕ) :
    Preprint.scaledLayerTaylor f (n:ℤ) n ≠ 0 := by
  intro hz
  have hh := (Preprint.taylor_cost f n n).2.2
  rw [hz, mul_zero] at hh
  have hleg : LegendreValue n (chi f) ≠ 0 := by
    rcases chi_even_values f hq with hc | hc
    · rw [hc, (prop12_legendre_endpoints n).1]; norm_num
    · rw [hc, (prop12_legendre_endpoints n).2]
      exact pow_ne_zero _ (by norm_num)
  exact hleg (Complex.ofReal_injective hh.symm)

lemma odd_diagonal_nonzero (f : Flux) (hq : Odd f.q) (n : ℕ) :
    Preprint.scaledLayerTaylor f (2*n:ℕ) (2*n) ≠ 0 := by
  intro hz
  have hh := (Preprint.taylor_cost f (2*n:ℕ) (2*n)).2.2
  rw [hz, mul_zero, chi_odd f hq, (prop12_legendre_centre n).2] at hh
  have hbin : 0 < bin n := by
    unfold bin
    apply div_pos
    · exact_mod_cast (Nat.choose_pos (show n ≤ 2*n by omega))
    · positivity
  have hne : (-1:ℝ)^n*bin n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hbin.ne'
  exact hne (Complex.ofReal_injective hh.symm)

/-- Proposition B.4, necessity at even q: triangular induction in degree n. -/
lemma sampling_necessity_even (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (f : Flux) (hq : Even f.q)
    (heq : (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) =ᶠ[𝓝 0] (fun x => (M x:ℂ))) :
    ∀ n : ℕ, 1 ≤ n → liftedCosineMoment μ n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hc := sampling_taylor_cosine_sum μ a b hs f n
    rw [sampling_taylor_eq_mean μ f heq n] at hc
    have hsum : (∑ i ∈ Finset.range n,
        (liftedCosineMoment μ (i+1):ℂ)*Preprint.scaledLayerTaylor f (i+1:ℕ) n) =
        (liftedCosineMoment μ n:ℂ)*Preprint.scaledLayerTaylor f (n:ℤ) n := by
      calc
        _ = (liftedCosineMoment μ (n-1+1):ℂ)*
            Preprint.scaledLayerTaylor f (n-1+1:ℕ) n := by
          apply Finset.sum_eq_single (n-1)
          · intro i hi hine
            rw [ih (i+1) (by simp only [Finset.mem_range] at hi; omega) (by omega)]
            simp
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        _ = _ := by rw [Nat.sub_add_cancel hn]
    rw [hsum] at hc
    have hz : (liftedCosineMoment μ n:ℂ)*Preprint.scaledLayerTaylor f (n:ℤ) n = 0 := by
      linear_combination -hc/2
    have hm := (mul_eq_zero.mp hz).resolve_right (even_diagonal_nonzero f hq n)
    exact Complex.ofReal_injective hm

/-- Proposition B.4, necessity at odd q: triangular induction in degree 2n.
Odd harmonics cannot occur at this degree by the support clause of (8.4). -/
lemma sampling_necessity_odd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (f : Flux) (hq : Odd f.q)
    (heq : (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) =ᶠ[𝓝 0] (fun x => (M x:ℂ))) :
    ∀ n : ℕ, 1 ≤ n → liftedCosineMoment μ (2*n) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hc := sampling_taylor_cosine_sum μ a b hs f (2*n)
    rw [sampling_taylor_eq_mean μ f heq (2*n)] at hc
    have hsum : (∑ i ∈ Finset.range (2*n),
        (liftedCosineMoment μ (i+1):ℂ)*Preprint.scaledLayerTaylor f (i+1:ℕ) (2*n)) =
        (liftedCosineMoment μ (2*n):ℂ)*Preprint.scaledLayerTaylor f (2*n:ℕ) (2*n) := by
      calc
        _ = (liftedCosineMoment μ (2*n-1+1):ℂ)*
            Preprint.scaledLayerTaylor f (2*n-1+1:ℕ) (2*n) := by
          apply Finset.sum_eq_single (2*n-1)
          · intro i hi hine
            have hi' : i+1 < 2*n := by simp only [Finset.mem_range] at hi; omega
            rcases Nat.even_or_odd (i+1) with he | ho
            · obtain ⟨m, hm⟩ := he
              have hm' : i+1 = 2*m := by omega
              rw [hm', ih m (by omega) (by omega)]
              simp
            · have hz := (Preprint.taylor_cost f (i+1:ℕ) (2*n)).1 (by
                simp only [Int.natAbs_natCast]
                obtain ⟨m, hm⟩ := ho
                rintro ⟨j,hj⟩
                omega)
              rw [hz, mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ 2*n by omega)]
    rw [hsum] at hc
    have hz : (liftedCosineMoment μ (2*n):ℂ)*Preprint.scaledLayerTaylor f (2*n:ℕ) (2*n) = 0 := by
      linear_combination -hc/2
    have hm := (mul_eq_zero.mp hz).resolve_right (odd_diagonal_nonzero f hq n)
    exact Complex.ofReal_injective hm

end HarperSquare.ProveResults

