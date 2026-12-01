import HarperSquare.ProveCircuit.CircuitOrder
import HarperSquare.ProveCircuit.CircuitCluster

/-! Ordering the real lifts at the zero stop, the first step of Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace HarperSquare.ProveCircuit

/-- Sorting distinct stopped slopes within the two initial clusters orders
all phases on the first open half-turn. -/
lemma initial_phase_order (q : ℕ) (hq : 0 < q) (a b Θ : ℝ) (hab : a < b)
    (t : Fin (2*q) → ℝ → ℝ)
    (ht : ∀ j, Continuous (t j)) (d : Fin (2*q) → ℝ)
    (hd : ∀ j, HasDerivAt (t j) (d j) a)
    (hzero : ∀ j, t j a = if j.val < q then Θ else Θ+Real.pi)
    (hslope : ∀ i j, i < j → (i.val < q ↔ j.val < q) → d i < d j)
    (hsimple : ∀ k ∈ Ioo a b, Function.Injective (fun j => phase (t j k))) :
    ∀ k ∈ Ioo a b,
      StrictMono (fun j => t j k) ∧ ∀ i j, t i k-t j k < 2*Real.pi := by
  have hpairs : ∀ i j, i < j → ∀ᶠ k in 𝓝[>] a, t i k < t j k := by
    intro i j hij
    by_cases hi : i.val < q <;> by_cases hj : j.val < q
    · exact (positive_derivative_crossing (t j) (t i) a (d j) (d i) (hd j) (hd i)
        (by rw [hzero,hzero,if_pos hi,if_pos hj]) (hslope i j hij (by simp [hi,hj]))).2
    · have he : t i a < t j a := by rw [hzero,hzero,if_pos hi,if_neg hj]; linarith [Real.pi_pos]
      exact (((ht i).continuousAt.sub (ht j).continuousAt).eventually_lt_const (sub_neg.mpr he)).filter_mono
        nhdsWithin_le_nhds |>.mono (fun k hk => by change t i k-t j k < 0 at hk; linarith)
    · have : i.val < j.val := hij
      omega
    · exact (positive_derivative_crossing (t j) (t i) a (d j) (d i) (hd j) (hd i)
        (by rw [hzero,hzero,if_neg hi,if_neg hj]) (hslope i j hij (by simp [hi,hj]))).2
  have hmono : ∀ᶠ k in 𝓝[>] a, StrictMono (fun j => t j k) := by
    have he : ∀ i j, ∀ᶠ k in 𝓝[>] a, i < j → t i k < t j k := by
      intro i j
      by_cases hij : i < j
      · exact (hpairs i j hij).mono (fun k hk _ => hk)
      · exact Eventually.of_forall (fun k hk => (hij hk).elim)
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with k hk
    exact fun i j hij => hk i j hij
  have hwidth : ∀ᶠ k in 𝓝[>] a, ∀ i j, t i k-t j k < 2*Real.pi := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hz : t i a-t j a < 2*Real.pi := by
      rw [hzero,hzero]
      split_ifs <;> linarith [Real.pi_pos]
    exact (((ht i).continuousAt.sub (ht j).continuousAt).eventually_lt_const hz).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ k in 𝓝[>] a, k < b :=
    (show ∀ᶠ k in 𝓝 a, k < b from Iio_mem_nhds hab).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hw,hsb,has⟩ := (hmono.and (hwidth.and (hb.and self_mem_nhdsWithin))).exists
  exact phase_order_on_connected (Ioo a b) isPreconnected_Ioo t ht hsimple
    s ⟨has,hsb⟩ hs hw

end HarperSquare.ProveCircuit
