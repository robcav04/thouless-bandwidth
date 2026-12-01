import HarperSquare.ProveCircuit.CircuitSpectrum
import HarperSquare.ProveCircuit.CircuitPermutation
import HarperSquare.ProveCircuit.CircuitZeroWindow

/-! Proposition 7.1: the two stopped reversals identify the actual monodromy. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter HarperSquare.Preprint
namespace HarperSquare.ProveCircuit

/-- Carry the ordered zero-stop lifts through π and 2π. The two reversals
are the printed argument of Proposition 7.1, with the shifted-window sum
fixing the first cluster and the zero-sum return fixing the second. -/
lemma resolved_turn_reversals (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t)
    (A : OrderedPhaseFamily f t C 0 (-Real.pi/2)) :
    ∃ a : Fin (2*f.q), f.q ∣ a.val+f.p ∧ ∃ D : LiftedSpectrum f t C,
      (∀ m, D.rank m = A.rank (clusterReflection f a (clusterReversal f.q m))) ∧
      (∀ m, D.theta m (2*Real.pi) = if m.val < f.q then -Real.pi/2 else -Real.pi/2+Real.pi) ∧
      (∀ i j, i < j → (i.val < f.q ↔ j.val < f.q) → D.d i (2*Real.pi) < D.d j (2*Real.pi)) := by
  let S := A.spectrum
  have hS : ∀ k ∈ Ioo (0:ℝ) Real.pi, StrictMono (fun i => S.theta i k) ∧
      ∀ i j, S.theta i k-S.theta j k < 2*Real.pi := physical_zero_ordered f t C A
  have hlim := phase_order_limit_left 0 Real.pi Real.pi_pos S.theta
    (fun i => (S.continuous i).continuousAt) hS
  let i0 : Fin (2*f.q) := ⟨0,by have := f.q_pos; omega⟩
  obtain ⟨a,Θ,hapos,haq,hwin,hΘ⟩ := stopped_window_clusters f.q f.q_pos
    (fun i => S.theta i Real.pi) hlim.1 hlim.2
    (fun i j => (S.pi_square ht i).trans (S.pi_square ht j).symm) (S.pi_cluster_count ht i0)
  have hcong := cluster_start_congruence f (fun i => S.theta i Real.pi) a Θ
    (physical_zero_sum f t C A Real.pi) hwin (hΘ.trans (S.pi_square ht i0))
  let R := S.rotate a
  have hR : ∀ k ∈ Ioo (0:ℝ) Real.pi, StrictMono (fun i => R.theta i k) := by
    intro k hk
    exact (S.rotate_order a k (hS k hk).1 (hS k hk).2).1
  have hsin : ∀ k ∈ Ioo Real.pi (2*Real.pi), Real.sin k ≠ 0 := by
    intro k hk
    have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < k-Real.pi by linarith [hk.1])
      (show k-Real.pi < Real.pi by linarith [hk.2])
    have he : Real.sin (k-Real.pi) = -Real.sin k := by simp [Real.sin_sub]
    have hn : Real.sin k < 0 := by linarith
    exact hn.ne
  let B := R.reverse
  have hB := R.reversed_order 0 Real.pi (2*Real.pi) Θ Real.pi_pos (by linarith [Real.pi_pos])
    hwin (signed_pi_jet_injective f t ht C) hR hsin
  have hBsum (k : ℝ) : (∑ i, B.theta i k) = 2*Real.pi*a.val := by
    calc
      _ = ∑ i, R.theta i k := R.reverse_sum k
      _ = (∑ i, S.theta i k)+2*Real.pi*a.val := S.rotate_sum a k
      _ = _ := by
        change (∑ i, A.theta i k)+2*Real.pi*a.val = 2*Real.pi*a.val
        rw [physical_zero_sum f t C A k]
        simp
  let E := (B.rotate (-a)).shift
  have hEsum (k : ℝ) : (∑ i, E.theta i k) = 0 := B.unrotate_sum a hapos k (hBsum k)
  have hE : ∀ k ∈ Ioo Real.pi (2*Real.pi), StrictMono (fun i => E.theta i k) ∧
      ∀ i j, E.theta i k-E.theta j k < 2*Real.pi := by
    intro k hk
    have hh := B.rotate_order (-a) k (hB k hk).1 (hB k hk).2
    exact (B.rotate (-a)).shift_order k hh.1 hh.2
  have hElim := phase_order_limit_left Real.pi (2*Real.pi) (by linarith [Real.pi_pos])
    E.theta (fun i => (E.continuous i).continuousAt) hE
  have hEzero := zero_window_normalized f.q f.q_pos (fun i => E.theta i (2*Real.pi))
    hElim.1 hElim.2 (E.turn_zero_square ht) (E.turn_zero_count ht i0) (hEsum _)
  have hEinit (m : Fin (2*f.q)) : E.theta m (2*Real.pi) =
      if m.val < f.q then -Real.pi/2 else -Real.pi/2+Real.pi := by
    rw [hEzero]
    split_ifs <;> ring
  have hanti := stopped_slopes_antitone f.q Real.pi (2*Real.pi) (-Real.pi/2)
    (by linarith [Real.pi_pos]) E.theta (fun i => E.d i (2*Real.pi))
    (fun i => E.derivative i (2*Real.pi)) hEinit
    (E.jets_injective _ (translated_zero_jet_injective f t ht C)) (fun k hk => (hE k hk).1)
  let D := E.reverse
  refine ⟨a,hcong,D,?_,?_,?_⟩
  · intro m
    change A.rank (rankRotation a (clusterReversal f.q (rankRotation (-a) (clusterReversal f.q m)))) = _
    rw [rankRotation_neg]
    rfl
  · intro m
    change E.theta (clusterReversal f.q m) (2*Real.pi) = _
    rw [hEinit]
    simp only [clusterReversal_half]
  · intro i j hij hh
    change E.d (clusterReversal f.q i) (2*Real.pi) < E.d (clusterReversal f.q j) (2*Real.pi)
    apply hanti _ _ (clusterReversal_anti f.q i j hij hh)
    simpa only [clusterReversal_half] using hh.symm

/-- The actual analytic continuation is the cyclic rank shift +2p. This is
the ordered-lift, zero-sum, two-reversal proof of Proposition 7.1. -/
lemma physical_ranked_lifts (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    ∃ A : OrderedPhaseFamily f t C 0 (-Real.pi/2),
      ∀ m, C.monodromy (A.rank m) = A.rank (rankMonodromy f m) := by
  obtain ⟨A⟩ := physical_zero_lifts f t ht C
  obtain ⟨a,ha,D,hrank,hDinit,hDslopes⟩ := resolved_turn_reversals f t ht C A
  let P : Fin (2*f.q) → Fin (2*f.q) := fun m => A.rank.symm (C.monodromy (D.rank m))
  have hlabel (m : Fin (2*f.q)) : A.rank (P m) = C.monodromy (D.rank m) :=
    A.rank.apply_symm_apply _
  have hz (m : Fin (2*f.q)) : C.z (D.rank m) (2*Real.pi) = C.z (A.rank (P m)) 0 := by
    rw [hlabel]
    simpa only [zero_add] using C.turn_z (D.rank m) 0
  have hdz (m : Fin (2*f.q)) : deriv (C.z (D.rank m)) (2*Real.pi) =
      deriv (C.z (A.rank (P m))) 0 := by
    rw [hlabel]
    simpa only [zero_add] using signed_turn_derivative f t C (D.rank m) 0
  have hphase (m : Fin (2*f.q)) : D.theta m (2*Real.pi) = A.theta (P m) 0 := by
    apply phase_locally_injective 0
    · rw [hDinit]
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · rw [A.initial]
      split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · rw [D.phase,A.phase]
      exact hz m
  have hslope (m : Fin (2*f.q)) : D.d m (2*Real.pi) = A.d (P m) 0 := by
    change D.d m (2*Real.pi) = A.spectrum.d (P m) 0
    rw [D.derivative_value,A.spectrum.derivative_value,hz,hdz]
    rfl
  have hmatch := finite_jet_matching
    (fun m => A.theta m 0) (fun m => A.d m 0)
    (fun m => D.theta m (2*Real.pi)) (fun m => D.d m (2*Real.pi))
    (phase_jets_strictMono f.q (-Real.pi/2) _ _ A.initial A.sorted_slopes)
    (phase_jets_strictMono f.q (-Real.pi/2) _ _ hDinit hDslopes) P hphase hslope
  have hreturn (m : Fin (2*f.q)) : C.monodromy (D.rank m) = A.rank m := by
    have hh := congrArg A.rank (congrFun hmatch m)
    change A.rank (P m) = A.rank m at hh
    rw [hlabel] at hh
    exact hh
  refine ⟨A,?_⟩
  intro m
  have hh := hreturn (clusterReversal f.q (clusterReflection f a m))
  rw [hrank,clusterReversal_twice,clusterReflection_twice,two_cluster_reversals f a m ha] at hh
  exact hh

end HarperSquare.ProveCircuit
