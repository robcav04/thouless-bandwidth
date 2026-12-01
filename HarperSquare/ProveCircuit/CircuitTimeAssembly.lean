import HarperSquare.ProveCircuit.CircuitFamily
import HarperSquare.ProveCircuit.CircuitTurns

/-! The elapsed-time conclusion of Proposition 7.1 from Proposition 6.5. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set MeasureTheory HarperSquare.Preprint
namespace HarperSquare.ProveCircuit

lemma signed_orientation_density (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : SignedBranches f t) (b : Bool) (k : ℝ) :
    (∑ j, C.speed (b,j) k) = if b then R f k t else -R f k t := by
  have hpos (j : Fin f.q) : 0 < C.speed (true,j) k := (C.sign true j k).mpr rfl
  have hneg (j : Fin f.q) : C.speed (false,j) k < 0 := by
    have hn : ¬0 < C.speed (false,j) k := fun h => by simpa using (C.sign false j k).mp h
    exact lt_of_le_of_ne (le_of_not_gt hn) (C.nonzero (false,j) k)
  have hzero := signed_total_time_zero f t ht C k
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hzero
  have hd := C.density k
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hd
  simp only [abs_of_pos (hpos _),abs_of_neg (hneg _),Finset.sum_neg_distrib] at hd
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith

/-- After q turns the branch has traversed every member of its signed
orientation once. Proposition 6.5 therefore gives elapsed time 4K(x), as in
the last paragraph of the proof of Proposition 7.1. -/
lemma ranked_elapsed_period (f : Flux) (x : ℝ) (hx : |x| < 1)
    (C : SignedBranches f (4*x)) (e : Fin (2*f.q) ≃ (Bool × Fin f.q))
    (hturn : ∀ m k, C.speed (e m) (k+2*Real.pi) = C.speed (e (rankMonodromy f m)) k)
    (m : Fin (2*f.q)) :
    |∫ k in (0:ℝ)..(2*Real.pi*f.q), C.speed (e m) k| = 4*K x := by
  classical
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith
  let v : Fin (2*f.q) → ℝ → ℝ := fun i => C.speed (e i)
  let orbit : Fin f.q → Fin (2*f.q) := fun n => (rankMonodromy f)^[n.val] m
  let b := (e m).1
  have hb (n : Fin f.q) : (e (orbit n)).1 = b := by
    have hv := ranked_turn_iterate f v hturn n.val m 0
    simp only [zero_add] at hv
    have hl := C.sign (e (orbit n)).1 (e (orbit n)).2 0
    have hr := C.sign (e m).1 (e m).2 (2*Real.pi*n.val)
    have hh : ((e (orbit n)).1=true) ↔ ((e m).1=true) := by
      rw [← hl,← hr]
      exact Iff.of_eq (congrArg (fun y : ℝ => 0<y) hv.symm)
    cases h1 : (e (orbit n)).1 <;> cases h2 : (e m).1 <;> simp_all [b]
  let ψ : Fin f.q → Fin f.q := fun n => (e (orbit n)).2
  have hψ : Function.Injective ψ := by
    intro i j hij
    apply rank_orbit_index_injective f m
    apply e.injective
    exact Prod.ext ((hb i).trans (hb j).symm) hij
  let σ : Equiv.Perm (Fin f.q) := Equiv.ofBijective ψ ⟨hψ,Finite.surjective_of_injective hψ⟩
  have hsum (k : ℝ) : (∑ n : Fin f.q, v (orbit n) k) =
      if b then R f k (4*x) else -R f k (4*x) := by
    calc
      _ = ∑ n : Fin f.q, C.speed (b,σ n) k := by
        apply Finset.sum_congr rfl
        intro n hn
        have he : e (orbit n) = (b,σ n) := Prod.ext (hb n) rfl
        change C.speed (e (orbit n)) k = _
        rw [he]
      _ = ∑ j : Fin f.q, C.speed (b,j) k := Equiv.sum_comp σ (fun j => C.speed (b,j) k)
      _ = _ := signed_orientation_density f (4*x) ht C b k
  have hmean := mean_interface.period f x (by constructor <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2])
  have hnonneg : 0 ≤ 4*K x := by
    rw [← hmean]
    apply intervalIntegral.integral_nonneg_of_forall (by positivity)
    intro k
    rw [C.density]
    positivity
  have he := ranked_circuit_integral f v
    (fun i => continuous_iff_continuousAt.mpr (fun k => (C.analytic_speed (e i) k).continuousAt)) hturn m
  change |∫ k in (0:ℝ)..(2*Real.pi*f.q), v m k| = _
  rw [he]
  have hfun : (fun k => ∑ n : Fin f.q, v ((rankMonodromy f)^[n.val] m) k) =
      fun k => if b then R f k (4*x) else -R f k (4*x) := funext hsum
  rw [hfun]
  cases b <;> simp [intervalIntegral.integral_neg,hmean,abs_of_nonneg hnonneg]

end HarperSquare.ProveCircuit
