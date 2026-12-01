import HarperSquare.ProveCircuit.CircuitPhase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Ordered phase lifts and stopped ordering reversals in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace HarperSquare.ProveCircuit

lemma strict_order_on_connected (S : Set ℝ) (hS : IsPreconnected S)
    (u v : ℝ → ℝ) (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hne : ∀ k ∈ S, u k ≠ v k) (a : ℝ) (ha : a ∈ S) (hab : u a < v a) :
    ∀ k ∈ S, u k < v k := by
  intro k hk
  by_contra hn
  obtain ⟨s,hs,he⟩ := hS.intermediate_value₂ ha hk hu hv hab.le (le_of_not_gt hn)
  exact hne s hs he

/-- A downward closed predicate on finite ranks is an initial segment. -/
lemma finite_rank_prefix {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (i : Fin N) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  classical
  constructor
  · intro hi
    have hs : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP j i (Finset.mem_Iic.mp hj) hi⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i.val) hc
  · intro hi
    by_contra hn
    have hs : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro j hj
      have hp := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      by_contra h
      exact hn (hP i j (le_of_not_gt h) hp)
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    exact (not_lt_of_ge hc) hi

/-- At a stopped spectrum there are two opposite phases. Within one lifted
cyclic window, every phase differs from the first by 0, π or 2π. -/
lemma opposite_phase_window (a b : ℝ) (hlo : 0 ≤ b-a) (hhi : b-a ≤ 2*Real.pi)
    (he : phase b ^ 2 = phase a ^ 2) :
    b-a = 0 ∨ b-a = Real.pi ∨ b-a = 2*Real.pi := by
  have hd (s : ℝ) : phase (2*s) = phase s ^ 2 := by
    simp [phase, two_mul, Complex.ofReal_add, add_mul, Complex.exp_add, pow_two]
  obtain ⟨n,hn⟩ := (phase_eq_iff (2*b) (2*a)).mp (by rw [hd,hd]; exact he)
  have hdiff : b-a = (n : ℝ)*Real.pi := by linarith
  have hn0 : 0 ≤ (n : ℝ) := by nlinarith [Real.pi_pos]
  have hn2 : (n : ℝ) ≤ 2 := by nlinarith [Real.pi_pos]
  have hn0' : 0 ≤ n := by exact_mod_cast hn0
  have hn2' : n ≤ 2 := by exact_mod_cast hn2
  have hc : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp_all

/-- Simple roots cannot change their cyclic order on an open half-turn.
The width condition prevents crossing the lifted end of the cyclic window. -/
lemma phase_order_on_connected {N : ℕ} (S : Set ℝ) (hS : IsPreconnected S)
    (t : Fin N → ℝ → ℝ) (ht : ∀ j, Continuous (t j))
    (hinj : ∀ k ∈ S, Function.Injective (fun j => phase (t j k)))
    (a : ℝ) (ha : a ∈ S) (hmono : StrictMono (fun j => t j a))
    (hwidth : ∀ i j, t i a - t j a < 2*Real.pi) :
    ∀ k ∈ S, StrictMono (fun j => t j k) ∧ ∀ i j, t i k - t j k < 2*Real.pi := by
  intro k hk
  constructor
  · intro i j hij
    apply strict_order_on_connected S hS (t i) (t j) (ht i).continuousOn (ht j).continuousOn
      (fun s hs he => (ne_of_lt hij) (hinj s hs (congrArg phase he))) a ha (hmono hij) k hk
  · intro i j
    by_cases hij : i = j
    · simp [hij,Real.pi_pos]
    · have hp (s : ℝ) : phase (t j s + 2*Real.pi) = phase (t j s) :=
        (phase_eq_iff _ _).mpr ⟨1,by simp⟩
      have hne (s : ℝ) (hs : s ∈ S) : t i s ≠ t j s + 2*Real.pi := by
        intro he
        exact hij (hinj s hs ((congrArg phase he).trans (hp s)))
      have hlt := strict_order_on_connected S hS (t i) (fun s => t j s + 2*Real.pi)
        (ht i).continuousOn ((ht j).add continuous_const).continuousOn hne a ha
        (by linarith [hwidth i j]) k hk
      linarith

/-- Distinct first derivatives reverse the order of two branches meeting at a
stop, exactly the local reversal used twice in Proposition 7.1. -/
lemma positive_derivative_crossing (u v : ℝ → ℝ) (a du dv : ℝ)
    (hu : HasDerivAt u du a) (hv : HasDerivAt v dv a)
    (he : u a = v a) (hd : dv < du) :
    (∀ᶠ k in 𝓝[<] a, u k < v k) ∧ (∀ᶠ k in 𝓝[>] a, v k < u k) := by
  have hh := hasDerivAt_iff_tendsto_slope_left_right.mp (hu.sub hv)
  have hp : 0 < du-dv := sub_pos.mpr hd
  constructor
  · filter_upwards [hh.1.eventually (Ioi_mem_nhds hp),self_mem_nhdsWithin] with k hk hka
    have hka : k < a := hka
    simp only [slope_def_field,Pi.sub_apply] at hk
    rw [he,sub_self,sub_zero] at hk
    have hn : u k-v k < 0 := (div_pos_iff.mp hk).resolve_left (by intro h; linarith [h.2]) |>.1
    linarith
  · filter_upwards [hh.2.eventually (Ioi_mem_nhds hp),self_mem_nhdsWithin] with k hk hka
    have hka : a < k := hka
    simp only [slope_def_field,Pi.sub_apply] at hk
    rw [he,sub_self,sub_zero] at hk
    have hn : 0 < u k-v k := (div_pos_iff.mp hk).resolve_right (by intro h; linarith [h.2]) |>.1
    linarith

end HarperSquare.ProveCircuit
