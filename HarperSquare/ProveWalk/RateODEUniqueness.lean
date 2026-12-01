import HarperSquare.ProveWalk.ComplexODEUniqueness

/-! Proposition 7.3 Step 2: compare the physical branch
with the complete orbit using its actual elapsed-time rate. Local
ODE uniqueness permits a continuous time-dependent scalar rate. -/
set_option autoImplicit false
noncomputable section
open scoped Topology NNReal
open Set Filter
namespace HarperSquare.ProveWalk

lemma analytic_rate_ode_unique (V : (ℂ × ℂ) → (ℂ × ℂ))
    (rate : ℝ → ℂ) (F G : ℝ → (ℂ × ℂ)) (t₀ : ℝ)
    (hV : AnalyticAt ℂ V (F t₀)) (hrate : ContinuousAt rate t₀)
    (hF : ContinuousAt F t₀) (hG : ContinuousAt G t₀)
    (hFd : ∀ᶠ t in 𝓝 t₀, HasDerivAt F (rate t • V (F t)) t)
    (hGd : ∀ᶠ t in 𝓝 t₀, HasDerivAt G (rate t • V (G t)) t)
    (hinit : F t₀ = G t₀) : F =ᶠ[𝓝 t₀] G := by
  obtain ⟨K,U,hU,hLip⟩ :=
    (show ContDiffAt ℂ 1 V (F t₀) from hV.contDiffAt).exists_lipschitzOnWith
  let B : ℝ≥0 := ‖rate t₀‖₊+1
  have hB₀ : ‖rate t₀‖₊ < B := by dsimp only [B]; exact lt_add_one _
  have hBlt : ∀ᶠ t in 𝓝 t₀, ‖rate t‖₊ < B :=
    hrate.nnnorm.preimage_mem_nhds (isOpen_Iio.mem_nhds hB₀)
  have hB : ∀ᶠ t in 𝓝 t₀, ‖rate t‖₊ ≤ B := hBlt.mono (fun _ h => h.le)
  have hscaled : ∀ᶠ t in 𝓝 t₀, LipschitzOnWith (B*K) (fun p => rate t • V p) U := by
    filter_upwards [hB] with t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm,← smul_sub,norm_smul]
    have hdist : ‖V a-V b‖ ≤ (K:ℝ)*dist a b := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul a ha b hb
    calc
      ‖rate t‖*‖V a-V b‖ ≤ ‖rate t‖*((K:ℝ)*dist a b) :=
        mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ ≤ ((B*K:ℝ≥0):ℝ)*dist a b := by
        have htR : ‖rate t‖ ≤ (B:ℝ) := ht
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htR (NNReal.coe_nonneg K)) (dist_nonneg : 0 ≤ dist a b)
        simpa only [NNReal.coe_mul,mul_assoc] using hmul
  have hFmem : ∀ᶠ t in 𝓝 t₀, F t ∈ U := hF.preimage_mem_nhds hU
  have hGU : U ∈ 𝓝 (G t₀) := by rw [← hinit]; exact hU
  have hGmem : ∀ᶠ t in 𝓝 t₀, G t ∈ U := hG.preimage_mem_nhds hGU
  exact ODE_solution_unique_of_eventually (v := fun t p => rate t • V p) (s := fun _ => U)
    hscaled (hFd.and hFmem) (hGd.and hGmem) hinit

end HarperSquare.ProveWalk


