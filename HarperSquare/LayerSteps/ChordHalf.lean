import HarperSquare.ProveRates.ChordBudget

/-! Proposition 8.2, Step 3: retain the printed minimum index and the
half-period harmonic sum, including the empty period-one sum. -/
noncomputable section
open Finset
namespace HarperSquare.LayerSteps

/-- Each distance from an endpoint occurs at most twice. -/
theorem min_reciprocal_sum (q : ℕ) :
    (∑ j ∈ range (q-1), (1:ℝ)/(min (j+1) (q-(j+1)):ℕ)) ≤
      2*∑ n ∈ range (q/2), (1:ℝ)/(n+1:ℕ) := by
  classical
  let S := range (q-1)
  let T := range (q/2)
  have hm (j : ℕ) (hj : j ∈ S) : min (j+1) (q-(j+1))-1 ∈ T := by
    simp only [S, mem_range] at hj
    simp only [T, mem_range]
    omega
  have he : (∑ j ∈ S, (1:ℝ)/(min (j+1) (q-(j+1)):ℕ)) =
      ∑ n ∈ T, ∑ j ∈ S with min (j+1) (q-(j+1))-1=n,
        (1:ℝ)/(min (j+1) (q-(j+1)):ℕ) := by
    rw [sum_fiberwise_of_maps_to hm]
  rw [he, mul_sum]
  apply sum_le_sum
  intro n hn
  let U := S.filter (fun j => min (j+1) (q-(j+1))-1=n)
  have hsub : U ⊆ {n,q-n-2} := by
    intro j hj
    simp only [U, mem_filter, S, mem_range] at hj
    simp only [mem_insert, mem_singleton]
    omega
  have hcard : U.card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  have hval (j : ℕ) (hj : j ∈ U) :
      (1:ℝ)/(min (j+1) (q-(j+1)):ℕ) = 1/(n+1:ℕ) := by
    have hh := mem_filter.mp hj
    have hjr : j<q-1 := mem_range.mp hh.1
    congr 2
    omega
  change (∑ j ∈ U, _) ≤ _
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Sine concavity applied on the closer half of the period. -/
theorem standard_chord_min (q k : ℕ) (hq : 0<q) (hk : 0<k) (hkq : k<q) :
    ‖1-(Complex.exp (2*Real.pi*Complex.I/q))^k‖⁻¹ ≤
      (q:ℝ)/4*(1/(min k (q-k):ℕ)) := by
  let θ : ℝ := Real.pi*k/q
  have hqr : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hkr : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hkqr : (k:ℝ)<q := Nat.cast_lt.mpr hkq
  have hθ : 0<θ := div_pos (mul_pos Real.pi_pos hkr) hqr
  have hθπ : θ<Real.pi := by
    dsimp [θ]
    apply (div_lt_iff₀ hqr).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hkqr)]
  have he : (Complex.exp (2*Real.pi*Complex.I/q))^k =
      Complex.exp (((2*θ:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [he, AMOBackground.ChordLength.norm_one_sub_exp_double,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)]
  by_cases hh : k ≤ q-k
  · rw [min_eq_left hh]
    have hhalf : θ ≤ Real.pi/2 := by
      dsimp [θ]
      apply (div_le_iff₀ hqr).mpr
      have hkn : (k:ℝ)+(k:ℝ) ≤ q := by exact_mod_cast (show k+k≤q by omega)
      nlinarith [Real.pi_pos]
    have hi := Preprint.inverse_sine_linear θ hθ hhalf
    convert hi using 1
    dsimp [θ]
    field_simp <;> ring
  · rw [min_eq_right (by omega : q-k≤k)]
    have hhalf : Real.pi-θ ≤ Real.pi/2 := by
      dsimp [θ]
      have hkn : (q:ℝ) ≤ k+k := by exact_mod_cast (show q≤k+k by omega)
      have hh' : Real.pi/2 ≤ Real.pi*k/q := by
        apply (le_div_iff₀ hqr).mpr
        nlinarith [Real.pi_pos]
      linarith
    have hi := Preprint.inverse_sine_linear (Real.pi-θ) (by linarith) hhalf
    rw [Real.sin_pi_sub] at hi
    convert hi using 1
    dsimp [θ]
    rw [Nat.cast_sub hkq.le]
    field_simp <;> ring

/-- The complete three inequalities in the printed harmonic-budget display. -/
theorem central_chord_half_chain (f : Flux) :
    (∑ j ∈ range (f.q-1), (chord f (j+1))⁻¹) ≤
      (f.q:ℝ)/4*∑ j ∈ range (f.q-1), (1:ℝ)/(min (j+1) (f.q-(j+1)):ℕ) ∧
    (f.q:ℝ)/4*(∑ j ∈ range (f.q-1), (1:ℝ)/(min (j+1) (f.q-(j+1)):ℕ)) ≤
      (f.q:ℝ)/2*∑ n ∈ range (f.q/2), (1:ℝ)/(n+1:ℕ) ∧
    (f.q:ℝ)/2*(∑ n ∈ range (f.q/2), (1:ℝ)/(n+1:ℕ)) ≤
      (f.q:ℝ)/2*Lambda f := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/f.q)
  have hζ : IsPrimitiveRoot ζ f.q := Complex.isPrimitiveRoot_exp f.q f.q_pos.ne'
  have he := LayerProofs.sum_primitive_powers (omega_primitive f) hζ (fun z => ‖1-z‖⁻¹)
  rw [LayerProofs.omit_zero f.q f.q_pos, LayerProofs.omit_zero f.q f.q_pos] at he
  refine ⟨?_,?_,?_⟩
  · change (∑ j ∈ range (f.q-1), ‖1-omega f^(j+1)‖⁻¹) ≤ _
    rw [he, mul_sum]
    apply sum_le_sum
    intro j hj
    exact standard_chord_min f.q (j+1) f.q_pos (by omega) (by have := mem_range.mp hj; omega)
  · have hh := mul_le_mul_of_nonneg_left (min_reciprocal_sum f.q)
      (show 0≤(f.q:ℝ)/4 by positivity)
    nlinarith
  · have hh := LayerProofs.harmonic_estimate (f.q/2)
    have hq : ((f.q/2+1:ℕ):ℝ) ≤ f.q := by exact_mod_cast (show f.q/2+1≤f.q by have := f.q_pos; omega)
    have hl := Real.log_le_log (by positivity : (0:ℝ)<((f.q/2+1:ℕ):ℝ)) hq
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [Lambda]
    push_cast at hl ⊢
    have hn : 0 ≤ (1:ℝ)/((f.q/2+1:ℕ):ℝ) := by positivity
    push_cast at hn
    linarith

theorem central_chord_budget_half (f : Flux) :
    (∑ j ∈ range (f.q-1), (chord f (j+1))⁻¹) ≤ (f.q:ℝ)/2*Lambda f :=
  (central_chord_half_chain f).1.trans
    ((central_chord_half_chain f).2.1.trans (central_chord_half_chain f).2.2)

end HarperSquare.LayerSteps
