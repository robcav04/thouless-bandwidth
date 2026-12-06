import HarperSquare.ProveCircuit.CircuitWindow

/-! Endpoint limits and differentiation of lifted cyclic windows in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

lemma rankRotation_neg {N : ℕ} [NeZero N] (a : Fin N) :
    rankRotation (-a) = (rankRotation a).symm := by
  apply Equiv.ext
  intro m
  apply (rankRotation a).injective
  rw [Equiv.apply_symm_apply]
  change (m + -a)+a = m
  abel

lemma negative_rank_values {N : ℕ} [NeZero N] (a : Fin N) (ha : 0 < a.val) :
    a.val+(-a).val = N := by
  change a.val+(N-a.val)%N = N
  rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have := a.isLt
  omega

/-- Rotate the shifted window back and subtract one whole turn from its lifts;
the sum returns to zero, as in the two-stop argument of Proposition 7.1. -/
lemma unrotate_phase_sum {N : ℕ} [NeZero N] (y : Fin N → ℝ) (a : Fin N)
    (ha : 0 < a.val) (hs : ∑ i, y i = 2*Real.pi*a.val) :
    (∑ i, (phaseWindow y (-a) i-2*Real.pi)) = 0 := by
  rw [Finset.sum_sub_distrib,phaseWindow_sum,hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (a.val:ℝ)+(-a).val = N := by exact_mod_cast negative_rank_values a ha
  linear_combination (2*Real.pi)*hn

lemma phase_sub_turn (a : ℝ) : phase (a-2*Real.pi) = phase a :=
  (phase_eq_iff _ _).mpr ⟨-1,by norm_num; ring⟩

lemma phaseWindow_continuous {N : ℕ} [NeZero N] (u : Fin N → ℝ → ℝ)
    (hu : ∀ i, Continuous (u i)) (a m : Fin N) :
    Continuous (fun k => phaseWindow (fun i => u i k) a m) :=
  (hu (rankRotation a m)).add continuous_const

lemma phaseWindow_hasDerivAt {N : ℕ} [NeZero N] (u : Fin N → ℝ → ℝ)
    (d : Fin N → ℝ) (k : ℝ) (hd : ∀ i, HasDerivAt (u i) (d i) k) (a m : Fin N) :
    HasDerivAt (fun s => phaseWindow (fun i => u i s) a m) (d (rankRotation a m)) k :=
  (hd (rankRotation a m)).add_const _

/-- Strict incoming order becomes non-strict order at the stopped endpoint;
the same limit keeps the lifted phase width at most 2π. -/
lemma phase_order_limit_left {N : ℕ} (a b : ℝ) (hab : a < b)
    (u : Fin N → ℝ → ℝ) (hu : ∀ i, ContinuousAt (u i) b)
    (hm : ∀ k ∈ Ioo a b, StrictMono (fun i => u i k) ∧
      ∀ i j, u i k-u j k < 2*Real.pi) :
    Monotone (fun i => u i b) ∧ ∀ i j, u i b-u j b ≤ 2*Real.pi := by
  have he : ∀ᶠ k in 𝓝[<] b, k ∈ Ioo a b := by
    filter_upwards [(show ∀ᶠ k in 𝓝 b, a < k from Ioi_mem_nhds hab).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with k hk hkb
    exact ⟨hk,hkb⟩
  constructor
  · intro i j hij
    exact le_of_tendsto_of_tendsto
      ((hu i).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
      ((hu j).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
      (he.mono (fun k hk => ((hm k hk).1.monotone hij)))
  · intro i j
    apply le_of_tendsto (((hu i).sub (hu j)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    exact he.mono (fun k hk => ((hm k hk).2 i j).le)

lemma phase_derivative_value (z : ℝ → ℂ) (u : ℝ → ℝ) (a d : ℝ)
    (hz : DifferentiableAt ℝ z a) (hn : ∀ k, ‖z k‖ = 1)
    (hu : HasDerivAt u d a) (hp : ∀ k, phase (u k) = z k) :
    d = (deriv z a/z a).im :=
  hu.unique (phase_lift_hasDerivAt z u a (deriv z a) hn hu.continuousAt hp hz.hasDerivAt)

end HarperSquare.ProveCircuit
