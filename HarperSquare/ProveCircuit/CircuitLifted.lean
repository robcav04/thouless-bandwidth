import HarperSquare.ProveCircuit.CircuitJets
import HarperSquare.ProveCircuit.CircuitStopData

/-! Ordered real lifts of the complete physical spectrum, Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

lemma card_filter_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (P : κ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i => P (e i))).card = (Finset.univ.filter P).card := by
  classical
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Equiv.sum_comp e (fun j => if P j then (1:ℕ) else 0)

lemma phase_sum_eq_prod {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    phase (∑ i, u i) = ∏ i, phase (u i) := by
  simp [phase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

structure OrderedPhaseFamily (f : Flux) (t : ℝ) (C : SignedBranches f t) (a Θ : ℝ) where
  rank : Fin (2*f.q) ≃ (Bool × Fin f.q)
  theta : Fin (2*f.q) → ℝ → ℝ
  continuous : ∀ m, Continuous (theta m)
  phase : ∀ m k, HarperSquare.phase (theta m k) = C.z (rank m) k
  initial : ∀ m, theta m a = if m.val < f.q then Θ else Θ+Real.pi
  d : Fin (2*f.q) → ℝ → ℝ
  derivative : ∀ m k, HasDerivAt (theta m) (d m k) k
  sorted_slopes : ∀ i j, i < j → (i.val < f.q ↔ j.val < f.q) → d i a < d j a
  phase_sum : ∀ k, ∑ m, theta m k = f.q*(2*Θ+Real.pi)

/-- Sort the distinct stopped phase jets, and lift every physical root to a
continuous real phase. No regular branch is discarded. -/
lemma ordered_physical_lifts (f : Flux) (t : ℝ) (C : SignedBranches f t) (a Θ : ℝ)
    (hspectrum : ∀ i, C.z i a = phase Θ ∨ C.z i a = -phase Θ)
    (hcard : (Finset.univ.filter (fun i => C.z i a = phase Θ)).card = f.q)
    (hjet : Function.Injective (fun i => (C.z i a,deriv (C.z i) a))) :
    Nonempty (OrderedPhaseFamily f t C a Θ) := by
  classical
  let A : (Bool × Fin f.q) → ℝ := fun i => if C.z i a = phase Θ then Θ else Θ+Real.pi
  have hπ : phase Real.pi = -1 := by simp [HarperSquare.phase,Complex.exp_pi_mul_I]
  have hAphase (i : Bool × Fin f.q) : phase (A i) = C.z i a := by
    dsimp [A]
    split_ifs with h
    · exact h.symm
    · rcases hspectrum i with hi | hi
      · exact (h hi).elim
      · rw [StopProofs.phase_add,hπ,mul_neg_one,hi]
  have hAlower (i : Bool × Fin f.q) : Θ ≤ A i := by dsimp [A]; split_ifs <;> linarith [Real.pi_pos]
  have hAeq (i : Bool × Fin f.q) : A i = Θ ↔ C.z i a = phase Θ := by
    dsimp [A]
    split_ifs <;> simp_all [Real.pi_pos.ne']
  have hlu (i : Bool × Fin f.q) := phase_lift (C.z i)
    (continuous_iff_continuousAt.mpr (fun k => (C.analytic_z i k).continuousAt))
    (C.unit i) a (A i) (hAphase i)
  let u := fun i => Classical.choose (hlu i)
  have hu (i) := Classical.choose_spec (hlu i)
  have hinit (i : Bool × Fin f.q) : u i a = A i := (hu i).2.1
  have hproj (i : Bool × Fin f.q) (k : ℝ) : phase (u i k) = C.z i k := (hu i).2.2 k
  let D : (Bool × Fin f.q) → ℝ → ℝ := fun i k => (deriv (C.z i) k / C.z i k).im
  have hD (i : Bool × Fin f.q) (k : ℝ) : HasDerivAt (u i) (D i k) k :=
    phase_lift_hasDerivAt (C.z i) (u i) k (deriv (C.z i) k) (C.unit i)
      (hu i).1.continuousAt (hu i).2.2 (C.analytic_z i k).differentiableAt.hasDerivAt
  have hinj : Function.Injective (fun i => (A i,D i a)) := by
    have hh := phase_jets_injective C.z u a (fun i => D i a)
      (fun i => hD i a) (fun i => (hu i).2.2) hjet
    intro i j hij
    apply hh
    change (u i a,D i a) = (u j a,D j a)
    rw [hinit,hinit]
    exact hij
  obtain ⟨e,hemono,heslope⟩ := sort_stopped_jets (2*f.q)
    (by simp [Fintype.card_prod]) A (fun i => D i a) hinj
  have hcount : (Finset.univ.filter (fun m => A (e m)=Θ)).card = f.q := by
    calc
      _ = (Finset.univ.filter (fun j => A j=Θ)).card := card_filter_equiv e (fun j => A j=Θ)
      _ = _ := by simpa only [hAeq] using hcard
  have hz (m : Fin (2*f.q)) : A (e m) = if m.val < f.q then Θ else Θ+Real.pi := by
    have hp (j : Fin (2*f.q)) : A (e j)=Θ ↔ j.val < f.q := by
      have hh := finite_rank_prefix (fun m => A (e m)=Θ)
        (fun i j hij hj => le_antisymm ((hemono hij).trans_eq hj) (hAlower (e i))) j
      simpa only [hcount] using hh
    split_ifs with hm
    · exact (hp m).mpr hm
    · have hn : A (e m) ≠ Θ := fun he => hm ((hp m).mp he)
      dsimp [A]
      split_ifs with hm'
      · exact (hn (by simp [A,hm'])).elim
      · rfl
  have hsum (k : ℝ) : (∑ m, u (e m) k) = f.q*(2*Θ+Real.pi) := by
    have hp (s : ℝ) : phase (∑ m, u (e m) s) = 1 := by
      rw [phase_sum_eq_prod]
      simp_rw [hproj]
      rw [Equiv.prod_comp e (fun i => C.z i s)]
      exact signed_phase_product f t C s
    rw [phase_sum_constant (fun m => u (e m)) (fun m => (hu _).1) hp a k]
    calc
      _ = ∑ m : Fin (2*f.q), if m.val < f.q then Θ else Θ+Real.pi := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hu (e m)).2.1.trans (hz m)
      _ = _ := cluster_phase_sum f.q Θ
  refine ⟨⟨e,(fun m => u (e m)),(fun m => (hu _).1),(fun m => (hu _).2.2),
    (fun m => (hu _).2.1.trans (hz m)),(fun m => D (e m)),(fun m k => hD _ k),?_,hsum⟩⟩
  intro i j hij hhalf
  apply heslope i j hij
  rw [hz,hz]
  rcases hhalf with ⟨hi,hj⟩
  by_cases hh : i.val < f.q
  · rw [if_pos hh,if_pos (hi hh)]
  · have hn : ¬j.val < f.q := fun h => hh (hj h)
    rw [if_neg hh,if_neg hn]

end HarperSquare.ProveCircuit
