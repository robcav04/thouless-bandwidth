import HarperSquare.Interfaces
import HarperSquare.ProveCircuit.CircuitMonodromy
import HarperSquare.ProveCircuit.CircuitTimeAssembly

/-! The circuits of the physical branches (Proposition 7.1). This statement sits after `Interfaces`, whose momentum mean
(Proposition 6.5) its last clauses use. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.Preprint

/-- Proposition 7.1: every physical branch, both circuit orientations,
the cyclically ordered rank permutation, and exactly q turns per circuit.
Here `speed` is the signed time slope dτ/dk, including its analytic
continuation through the stops. The momentum velocity dk/dτ is its
reciprocal; nonvanishing gives the same strict sign for both quantities. -/
theorem physical_circuits (f : Flux) (x : ℝ) (hx : |x| < 1) :
    ∃ z : Fin (2*f.q) → ℝ → ℂ, ∃ speed : Fin (2*f.q) → ℝ → ℝ,
      (∀ m k, AnalyticAt ℝ (z m) k ∧ AnalyticAt ℝ (speed m) k ∧
        ‖z m k‖ = 1 ∧ speed m k ≠ 0 ∧
        (tiedTick f k (4*x)).charpoly.eval (z m k) = 0) ∧
      (∀ k : ℝ, Real.sin k ≠ 0 →
        Function.Injective (fun m => z m k) ∧
        tickRoots f k (4*x) = Finset.univ.image (fun m => z m k) ∧
        ∀ m, speed m k = elapsedSlope f k (z m k)) ∧
      (∃ θ : Fin (2*f.q) → ℝ, StrictMono θ ∧
        (∀ m, phase (θ m) = z m (Real.pi/2)) ∧
        (∀ m n, θ m-θ n < 2*Real.pi)) ∧
      (∀ m k, z m (k+2*Real.pi) = z (rankMonodromy f m) k ∧
        speed m (k+2*Real.pi) = speed (rankMonodromy f m) k) ∧
      (∀ m n : Fin (2*f.q), (Even m.val ↔ Even n.val) ↔
        ∃ a : ℕ, (rankMonodromy f)^[a] m = n) ∧
      (∀ (m : Fin (2*f.q)) (n : ℕ), (∀ k, z m (k+2*Real.pi*n) = z m k ∧
        speed m (k+2*Real.pi*n) = speed m k) ↔ f.q ∣ n) ∧
      (∀ m, |∫ k in (0:ℝ)..(2*Real.pi*f.q), speed m k| = 4*K x) ∧
      (∀ k, (Finset.univ.filter (fun m => 0 < speed m k)).card = f.q ∧
        R f k (4*x) = (∑ m, |speed m k|)/2) := by
  classical
  -- Proposition 7.1: ordered real lifts, the two stopped reversals,
  -- the zero-sum determination of m₀, and the momentum mean (Proposition 6.5).
  have ht : |4*x| < 4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  obtain ⟨C⟩ := ProveCircuit.signed_physical_branches f (4*x) ht
  obtain ⟨A,hA⟩ := ProveCircuit.physical_ranked_lifts f (4*x) ht C
  let z : Fin (2*f.q) → ℝ → ℂ := fun m => C.z (A.rank m)
  let speed : Fin (2*f.q) → ℝ → ℝ := fun m => C.speed (A.rank m)
  have hturnz (m : Fin (2*f.q)) (k : ℝ) : z m (k+2*Real.pi) = z (rankMonodromy f m) k := by
    change C.z (A.rank m) (k+2*Real.pi) = C.z (A.rank (rankMonodromy f m)) k
    rw [C.turn_z,hA]
  have hturnv (m : Fin (2*f.q)) (k : ℝ) : speed m (k+2*Real.pi) = speed (rankMonodromy f m) k := by
    change C.speed (A.rank m) (k+2*Real.pi) = C.speed (A.rank (rankMonodromy f m)) k
    rw [C.turn_speed,hA]
  have hinj (k : ℝ) (hk : Real.sin k ≠ 0) : Function.Injective (fun m => z m k) :=
    (C.distinct k hk).comp A.rank.injective
  have hex (k : ℝ) (hk : Real.sin k ≠ 0) : tickRoots f k (4*x) = Finset.univ.image (fun m => z m k) := by
    rw [C.exhaustive k hk]
    ext ζ
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨A.rank.symm i,by simpa only [z,Equiv.apply_symm_apply] using hi⟩
    · rintro ⟨m,hm⟩
      exact ⟨A.rank m,hm⟩
  refine ⟨z,speed,?_,?_,?_,?_,(fun m n => ProveCircuit.rank_orbits f m n),?_,?_,?_⟩
  · intro m k
    exact ⟨C.analytic_z _ k,C.analytic_speed _ k,C.unit _ k,C.nonzero _ k,C.root _ k⟩
  · intro k hk
    exact ⟨hinj k hk,hex k hk,fun m => C.running _ k hk⟩
  · obtain ⟨hm,hw⟩ := ProveCircuit.physical_zero_ordered f (4*x) C A (Real.pi/2)
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    exact ⟨fun m => A.theta m (Real.pi/2),hm,(fun m => A.phase m _),hw⟩
  · intro m k
    exact ⟨hturnz m k,hturnv m k⟩
  · intro m n
    exact ProveCircuit.ranked_return_iff f z speed hturnz hturnv
      (hinj (Real.pi/2) (by norm_num)) m n
  · intro m
    exact ProveCircuit.ranked_elapsed_period f x hx C A.rank hturnv m
  · intro k
    constructor
    · change (Finset.univ.filter (fun m => 0 < C.speed (A.rank m) k)).card = f.q
      rw [ProveCircuit.card_filter_equiv A.rank (fun j => 0 < C.speed j k)]
      exact ProveCircuit.signed_positive_count f (4*x) C k
    · change R f k (4*x) = (∑ m, |C.speed (A.rank m) k|)/2
      rw [Equiv.sum_comp A.rank (fun j => |C.speed j k|)]
      exact C.density k

end HarperSquare.Preprint
