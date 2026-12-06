import HarperSquare.ProveFlow.Reflections
import Mathlib.Topology.MetricSpace.Sequences

/-! Proposition 7.2, Step 2: a channel escaping to infinity would have its
straight diagonal term dominate the fixed trace. -/
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace HarperSquare.ProveFlow

def scalarChannel (c : Bool) (a b v d : ℂ) : Mat₂ ℂ :=
  if c then !![v,a;b,d] else !![d,a;b,v]

theorem ordered_zero_first (A : ℕ → Mat₂ ℂ) (hA : A 0 = 0) (n : ℕ)
    (hn : 0 < n) : ordered A n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [ordered, hA]
    · rw [ordered, ih (Nat.pos_of_ne_zero h), mul_zero]

theorem ordered_tendsto (A : ℕ → ℕ → Mat₂ ℂ) (B : ℕ → Mat₂ ℂ)
    (h : ∀ j i k, Tendsto (fun n => A n j i k) atTop (𝓝 (B j i k)))
    (q : ℕ) (i k : Fin 2) :
    Tendsto (fun n => ordered (A n) q i k) atTop (𝓝 (ordered B q i k)) := by
  induction q generalizing i k with
  | zero => exact tendsto_const_nhds
  | succ q ih =>
    simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((h q i 0).mul (ih 0 k)).add ((h q i 1).mul (ih 1 k))

theorem trace_ordered_tendsto (A : ℕ → ℕ → Mat₂ ℂ) (B : ℕ → Mat₂ ℂ)
    (h : ∀ j i k, Tendsto (fun n => A n j i k) atTop (𝓝 (B j i k))) (q : ℕ) :
    Tendsto (fun n => (ordered (A n) q).trace) atTop (𝓝 (ordered B q).trace) := by
  simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
    (ordered_tendsto A B h q 0 0).add (ordered_tendsto A B h q 1 1)

theorem ordered_const_smul (A : ℕ → Mat₂ ℂ) (c : ℂ) (q : ℕ) :
    ordered (fun j => c • A j) q = c^q • ordered A q := by
  induction q with
  | zero => simp [ordered]
  | succ q ih => simp [ordered, ih, smul_smul, pow_succ', mul_comm c]

/-- The dominance argument of Proposition 7.2, Step 2, followed by
Bolzano–Weierstrass: bounded off-diagonal and opposite-diagonal entries force
a finite convergent subsequence of the straight-channel coordinate. -/
theorem channel_trace_subsequence (c : Bool) (q : ℕ) (hq : 0 < q)
    (a b : ℕ → ℕ → ℂ) (a₀ b₀ : ℕ → ℂ)
    (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (a₀ j)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)))
    (v d : ℕ → ℂ) (d₀ C : ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (htrace : ∀ n, (ordered (fun j => scalarChannel c (a n j) (b n j) (v n) (d n)) q).trace = C) :
    ∃ v₀ : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀) := by
  by_cases hbound : ∃ R : ℝ, ∃ᶠ n in atTop, v n ∈ Metric.closedBall 0 R
  · obtain ⟨R, hR⟩ := hbound
    obtain ⟨v₀, _, φ, hφ, hv₀⟩ :=
      tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hR
    exact ⟨v₀, φ, hφ, hv₀⟩
  · -- If there is no bounded subsequence, divide each row by v → ∞.
    push Not at hbound
    have hnorm : Tendsto (fun n => ‖v n‖) atTop atTop := by
      apply tendsto_atTop.2
      intro R
      filter_upwards [hbound R] with n hn
      have hn' : ¬ ‖v n‖ ≤ R := by simpa using hn
      exact (lt_of_not_ge hn').le
    have hinv : Tendsto (fun n => (v n)⁻¹) atTop (𝓝 (0:ℂ)) :=
      Filter.tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hnorm)
    have hv : ∀ᶠ n in atTop, v n ≠ 0 := by
      filter_upwards [hnorm.eventually (eventually_gt_atTop 0)] with n hn
      exact norm_pos_iff.mp hn
    have hone : Tendsto (fun n => (v n)⁻¹*v n) atTop (𝓝 (1:ℂ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hv] with n hn
      exact (inv_mul_cancel₀ hn).symm
    let E : Mat₂ ℂ := scalarChannel c 0 0 1 0
    have hE : IsIdempotentElem E := by
      cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [E, scalarChannel, IsIdempotentElem, Matrix.mul_apply, Fin.sum_univ_two]
    have hrows (j : ℕ) (i k : Fin 2) :
        Tendsto (fun n => ((v n)⁻¹ • scalarChannel c (a n j) (b n j) (v n) (d n)) i k)
          atTop (𝓝 (E i k)) := by
      have ha' := hinv.mul (ha j)
      have hb' := hinv.mul (hb j)
      have hd' := hinv.mul hd
      cases c <;> fin_cases i <;> fin_cases k <;>
        simp only [scalarChannel, E, Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply]
      · simpa using hd'
      · simpa using ha'
      · simpa using hb'
      · exact hone
      · exact hone
      · simpa using ha'
      · simpa using hb'
      · simpa using hd'
    have hlimit := trace_ordered_tendsto _ (fun _ => E) hrows q
    have hprod (k : ℕ) : ordered (fun _ : ℕ => E) k = E^k := by
      induction k with
      | zero => rfl
      | succ q ih => simp [ordered, ih, pow_succ']
    have htraceE : (ordered (fun _ : ℕ => E) q).trace = 1 := by
      rw [hprod q, hE.pow_eq hq.ne']
      cases c <;> norm_num [E, scalarChannel, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have heq (n : ℕ) :
        (ordered (fun j => (v n)⁻¹ • scalarChannel c (a n j) (b n j) (v n) (d n)) q).trace =
          ((v n)⁻¹)^q*C := by
      rw [ordered_const_smul, Matrix.trace_smul, smul_eq_mul, htrace]
    simp_rw [heq] at hlimit
    rw [htraceE] at hlimit
    have hzero : Tendsto (fun n => ((v n)⁻¹)^q*C) atTop (𝓝 (0:ℂ)) := by
      simpa [zero_pow hq.ne'] using (hinv.pow q).mul_const C
    exact False.elim (zero_ne_one (tendsto_nhds_unique hzero hlimit))

end HarperSquare.ProveFlow

