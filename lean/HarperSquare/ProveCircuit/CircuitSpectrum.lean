import HarperSquare.ProveCircuit.CircuitPhysicalData
import HarperSquare.ProveCircuit.CircuitReversal

/-! Transport of ordered lifted spectra through the two stops, Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

structure LiftedSpectrum (f : Flux) (t : ℝ) (C : SignedBranches f t) where
  rank : Fin (2*f.q) ≃ (Bool × Fin f.q)
  theta : Fin (2*f.q) → ℝ → ℝ
  continuous : ∀ m, Continuous (theta m)
  phase : ∀ m k, HarperSquare.phase (theta m k) = C.z (rank m) k
  d : Fin (2*f.q) → ℝ → ℝ
  derivative : ∀ m k, HasDerivAt (theta m) (d m k) k

def OrderedPhaseFamily.spectrum {f : Flux} {t a Θ : ℝ} {C : SignedBranches f t}
    (A : OrderedPhaseFamily f t C a Θ) : LiftedSpectrum f t C :=
  ⟨A.rank,A.theta,A.continuous,A.phase,A.d,A.derivative⟩

namespace LiftedSpectrum
variable {f : Flux} {t : ℝ} {C : SignedBranches f t}

def rotate (S : LiftedSpectrum f t C) (a : Fin (2*f.q)) : LiftedSpectrum f t C where
  rank := (rankRotation a).trans S.rank
  theta := fun m k => phaseWindow (fun j => S.theta j k) a m
  continuous := phaseWindow_continuous S.theta S.continuous a
  phase := by intro m k; rw [phaseWindow_phase]; exact S.phase _ k
  d := fun m k => S.d (rankRotation a m) k
  derivative := fun m k => phaseWindow_hasDerivAt S.theta (fun j => S.d j k) k (fun j => S.derivative j k) a m

def reverse (S : LiftedSpectrum f t C) : LiftedSpectrum f t C where
  rank := (clusterReversal f.q).trans S.rank
  theta := fun m => S.theta (clusterReversal f.q m)
  continuous := fun m => S.continuous _
  phase := fun m => S.phase _
  d := fun m => S.d (clusterReversal f.q m)
  derivative := fun m => S.derivative _

def shift (S : LiftedSpectrum f t C) : LiftedSpectrum f t C where
  rank := S.rank
  theta := fun m k => S.theta m k-2*Real.pi
  continuous := fun m => (S.continuous m).sub continuous_const
  phase := by intro m k; rw [phase_sub_turn]; exact S.phase m k
  d := S.d
  derivative := fun m k => (S.derivative m k).sub_const _

lemma rotate_sum (S : LiftedSpectrum f t C) (a : Fin (2*f.q)) (k : ℝ) :
    (∑ m, (S.rotate a).theta m k) = (∑ m, S.theta m k)+2*Real.pi*a.val :=
  phaseWindow_sum (fun m => S.theta m k) a

lemma reverse_sum (S : LiftedSpectrum f t C) (k : ℝ) :
    (∑ m, S.reverse.theta m k) = ∑ m, S.theta m k :=
  Equiv.sum_comp (clusterReversal f.q) (fun m => S.theta m k)

lemma unrotate_sum (S : LiftedSpectrum f t C) (a : Fin (2*f.q)) (ha : 0 < a.val) (k : ℝ)
    (hs : ∑ m, S.theta m k = 2*Real.pi*a.val) :
    (∑ m, ((S.rotate (-a)).shift).theta m k) = 0 :=
  unrotate_phase_sum (fun m => S.theta m k) a ha hs

lemma rotate_order (S : LiftedSpectrum f t C) (a : Fin (2*f.q)) (k : ℝ)
    (hm : StrictMono (fun m => S.theta m k)) (hw : ∀ i j, S.theta i k-S.theta j k < 2*Real.pi) :
    StrictMono (fun m => (S.rotate a).theta m k) ∧
      ∀ i j, (S.rotate a).theta i k-(S.rotate a).theta j k < 2*Real.pi := phaseWindow_order _ hm hw a

lemma shift_order (S : LiftedSpectrum f t C) (k : ℝ)
    (hm : StrictMono (fun m => S.theta m k)) (hw : ∀ i j, S.theta i k-S.theta j k < 2*Real.pi) :
    StrictMono (fun m => S.shift.theta m k) ∧ ∀ i j, S.shift.theta i k-S.shift.theta j k < 2*Real.pi := by
  constructor
  · intro i j hij
    change S.theta i k-2*Real.pi < S.theta j k-2*Real.pi
    linarith [hm hij]
  · intro i j
    change (S.theta i k-2*Real.pi)-(S.theta j k-2*Real.pi) < _
    linarith [hw i j]

lemma jets_injective (S : LiftedSpectrum f t C) (a : ℝ)
    (hC : Function.Injective (fun i => (C.z i a,deriv (C.z i) a))) :
    Function.Injective (fun m => (S.theta m a,S.d m a)) := by
  apply phase_jets_injective (fun m => C.z (S.rank m)) S.theta a (fun m => S.d m a)
    (fun m => S.derivative m a) S.phase
  intro i j hij
  exact S.rank.injective (hC hij)

lemma derivative_value (S : LiftedSpectrum f t C) (m : Fin (2*f.q)) (k : ℝ) :
    S.d m k = (deriv (C.z (S.rank m)) k / C.z (S.rank m) k).im :=
  phase_derivative_value _ _ k _ (C.analytic_z _ k).differentiableAt (C.unit _) (S.derivative m k) (S.phase m)

lemma pi_square (S : LiftedSpectrum f t C) (ht : |t| < 4) (m : Fin (2*f.q)) :
    HarperSquare.phase (S.theta m Real.pi)^2 = -(omega f)⁻¹ := by
  rw [S.phase]
  exact physical_pi_square f t ht C _

lemma pi_cluster_count (S : LiftedSpectrum f t C) (ht : |t| < 4) (i : Fin (2*f.q)) :
    (Finset.univ.filter (fun j => HarperSquare.phase (S.theta j Real.pi)=HarperSquare.phase (S.theta i Real.pi))).card = f.q := by
  classical
  simp_rw [S.phase]
  rw [card_filter_equiv S.rank (fun j => C.z j Real.pi = C.z (S.rank i) Real.pi)]
  exact signed_pi_cluster_count f t ht C _

lemma turn_zero_square (S : LiftedSpectrum f t C) (ht : |t| < 4) (m : Fin (2*f.q)) :
    HarperSquare.phase (S.theta m (2*Real.pi))^2 = -1 := by
  rw [S.phase]
  rcases translated_zero_values f t ht C (S.rank m) with h | h <;> rw [h] <;> simp

lemma turn_zero_count (S : LiftedSpectrum f t C) (ht : |t| < 4) (i : Fin (2*f.q)) :
    (Finset.univ.filter (fun j => HarperSquare.phase (S.theta j (2*Real.pi))=HarperSquare.phase (S.theta i (2*Real.pi)))).card = f.q := by
  classical
  simp_rw [S.phase]
  rw [card_filter_equiv S.rank (fun j => C.z j (2*Real.pi) = C.z (S.rank i) (2*Real.pi))]
  exact translated_zero_cluster_count f t ht C _

lemma reversed_order (S : LiftedSpectrum f t C) (a b c Θ : ℝ) (hab : a < b) (hbc : b < c)
    (hz : ∀ j, S.theta j b = if j.val < f.q then Θ else Θ+Real.pi)
    (hjet : Function.Injective (fun i => (C.z i b,deriv (C.z i) b)))
    (hm : ∀ k ∈ Ioo a b, StrictMono (fun j => S.theta j k))
    (hs : ∀ k ∈ Ioo b c, Real.sin k ≠ 0) :
    ∀ k ∈ Ioo b c, StrictMono (fun j => S.reverse.theta j k) ∧
      ∀ i j, S.reverse.theta i k-S.reverse.theta j k < 2*Real.pi := by
  apply reversed_phases_ordered f.q f.q_pos a b c Θ hab hbc S.theta S.continuous
    (fun j => S.d j b) (fun j => S.derivative j b) hz (S.jets_injective b hjet) hm
  intro k hk i j hij
  apply S.rank.injective
  apply C.distinct k (hs k hk)
  simpa only [S.phase] using hij

end LiftedSpectrum
end HarperSquare.ProveCircuit
