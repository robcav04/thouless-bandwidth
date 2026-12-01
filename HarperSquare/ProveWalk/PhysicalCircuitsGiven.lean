import HarperSquare.PreprintCircuitTime

/-! Proposition 7.3 Step 2: use Proposition 7.1 as
stated. This named-data wrapper retains both orientations, rank
cycles, exact turn count, elapsed time and scan identity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

structure PhysicalCircuitData (f : Flux) (x : ℝ) where
  z : Fin (2*f.q) → ℝ → ℂ
  /-- Signed time slope dτ/dk, continued through stops; velocity is its reciprocal. -/
  speed : Fin (2*f.q) → ℝ → ℝ
  charts : ∀ m k, AnalyticAt ℝ (z m) k ∧ AnalyticAt ℝ (speed m) k ∧
    ‖z m k‖ = 1 ∧ speed m k ≠ 0 ∧ (tiedTick f k (4*x)).charpoly.eval (z m k) = 0
  running : ∀ k : ℝ, Real.sin k ≠ 0 → Function.Injective (fun m => z m k) ∧
    tickRoots f k (4*x) = Finset.univ.image (fun m => z m k) ∧
    ∀ m, speed m k = elapsedSlope f k (z m k)
  initial_order : ∃ θ : Fin (2*f.q) → ℝ, StrictMono θ ∧
    (∀ m, phase (θ m) = z m (Real.pi/2)) ∧ (∀ m n, θ m-θ n < 2*Real.pi)
  turn : ∀ m k, z m (k+2*Real.pi) = z (Preprint.rankMonodromy f m) k ∧
    speed m (k+2*Real.pi) = speed (Preprint.rankMonodromy f m) k
  cycles : ∀ m n : Fin (2*f.q), (Even m.val ↔ Even n.val) ↔
    ∃ a : ℕ, (Preprint.rankMonodromy f)^[a] m = n
  turn_period : ∀ (m : Fin (2*f.q)) (n : ℕ),
    (∀ k, z m (k+2*Real.pi*n) = z m k ∧ speed m (k+2*Real.pi*n) = speed m k) ↔ f.q ∣ n
  period_time : ∀ m, |∫ k in (0:ℝ)..(2*Real.pi*f.q), speed m k| = 4*K x
  scan : ∀ k, (Finset.univ.filter (fun m => 0 < speed m k)).card = f.q ∧
    R f k (4*x) = (∑ m, |speed m k|)/2

lemma physical_circuit_data (f : Flux) (x : ℝ) (hx : |x| < 1) :
    Nonempty (PhysicalCircuitData f x) := by
  obtain ⟨z,s,hchart,hrunning,horder,hturn,hcycles,hperiod,htime,hscan⟩ :=
    Preprint.physical_circuits f x hx
  exact ⟨⟨z,s,hchart,hrunning,horder,hturn,hcycles,hperiod,htime,hscan⟩⟩

end HarperSquare.ProveWalk
