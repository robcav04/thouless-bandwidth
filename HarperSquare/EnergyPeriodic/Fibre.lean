import HarperSquare.EnergyPeriodic.Periodic

set_option autoImplicit false

/-!
# Finite Bloch fibres

The fibre acts on the actual `q` lattice sites, with the usual nearest-neighbour
terms and the two seam multipliers `z` and `z⁻¹`. Its matrix therefore includes
both hopping contributions when `q = 2`.
-/

noncomputable section

namespace AubryAndre.Fibre

open Matrix Transfer Periodic

/-- The fibre's first lattice site. -/
def firstSite (q : ℕ) (hq : 2 ≤ q) : Fin q := ⟨0, by omega⟩

/-- The fibre's last lattice site. -/
def lastSite (q : ℕ) (hq : 2 ≤ q) : Fin q := ⟨q - 1, by omega⟩

/-- Forward hopping, including the seam into the following cell. -/
def rightHop (q : ℕ) (hq : 2 ≤ q) (z : ℂ) (v : Fin q → ℂ) (i : Fin q) : ℂ :=
  if h : i.val + 1 < q then v ⟨i.val + 1, h⟩ else z * v (firstSite q hq)

/-- Backward hopping, including the seam into the preceding cell. -/
def leftHop (q : ℕ) (hq : 2 ≤ q) (z : ℂ) (v : Fin q → ℂ) (i : Fin q) : ℂ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else z⁻¹ * v (lastSite q hq)

/-- The finite Bloch fibre as a linear map. -/
def fibreMap (w : ℤ → ℂ) (q : ℕ) (hq : 2 ≤ q) (z : ℂ) :
    (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun v i := rightHop q hq z v i + leftHop q hq z v i + w i.val * v i
  map_add' v v' := by
    ext i
    simp only [rightHop, leftHop, Pi.add_apply]
    split <;> split <;> ring
  map_smul' a v := by
    ext i
    simp only [rightHop, leftHop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> split <;> ring

/-- The matrix of the fibre in the coordinate basis of its `q` sites. -/
def fibreMatrix (w : ℤ → ℂ) (q : ℕ) (hq : 2 ≤ q) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  LinearMap.toMatrix' (fibreMap w q hq z)

/-- The fibre matrix's action agrees with the fibre linear map. -/
theorem fibreMatrix_mulVec (w : ℤ → ℂ) (q : ℕ) (hq : 2 ≤ q) (z : ℂ) (v : Fin q → ℂ) :
    fibreMatrix w q hq z *ᵥ v = fibreMap w q hq z v := by
  exact congrArg (fun f : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) => f v)
    (Matrix.toLin'_toMatrix' (fibreMap w q hq z))

/-- Restriction to the base cell. -/
def restrictCell (q : ℕ) (u : ℤ → ℂ) : Fin q → ℂ := fun i => u i.val

/-- Forward hopping on the restricted cell recovers the actual recurrence solution's next
value. -/
theorem rightHop_restrict {E : ℂ} {w u : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hu : IsBlochSolution E w q z u) (i : Fin q) :
    rightHop q hq z (restrictCell q u) i = u ((i.val : ℤ) + 1) := by
  unfold rightHop restrictCell
  split
  · simp
  · rename_i hi
    have hilast : i.val + 1 = q := by omega
    have hi' : (i.val : ℤ) + 1 = q := by exact_mod_cast hilast
    have hb := hu.2.2 0
    rw [hi']
    simpa [firstSite] using hb.symm

/-- Backward hopping on the restricted cell recovers the actual recurrence solution's previous
value. -/
theorem leftHop_restrict {E : ℂ} {w u : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hz : z ≠ 0) (hu : IsBlochSolution E w q z u) (i : Fin q) :
    leftHop q hq z (restrictCell q u) i = u ((i.val : ℤ) - 1) := by
  unfold leftHop restrictCell
  split
  · rename_i hi
    change u ((i.val - 1 : ℕ) : ℤ) = u ((i.val : ℤ) - 1)
    congr 1
    omega
  · rename_i hi
    have hi0 : i.val = 0 := by omega
    have hb := hu.2.2 (-1)
    have hlast : ((q - 1 : ℕ) : ℤ) = -1 + q := by omega
    simp only [lastSite, hlast, hb, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, hi0]
    norm_num

/-- Every Bloch solution restricts to an eigenvector equation for the finite fibre. -/
theorem bloch_restrict_eigenvector {E : ℂ} {w u : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hz : z ≠ 0) (hu : IsBlochSolution E w q z u) :
    fibreMatrix w q hq z *ᵥ restrictCell q u = E • restrictCell q u := by
  rw [fibreMatrix_mulVec]
  ext i
  change rightHop q hq z (restrictCell q u) i + leftHop q hq z (restrictCell q u) i +
    w i.val * u i.val = E * u i.val
  rw [rightHop_restrict hq hu i, leftHop_restrict hq hz hu i, hu.1 i.val]
  ring

/-- A Bloch solution's restriction to the base cell is never zero. -/
theorem bloch_restrict_ne_zero {E : ℂ} {w u : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hu : IsBlochSolution E w q z u) : restrictCell q u ≠ 0 := by
  intro hzero
  have h₀ : u 0 = 0 := by
    simpa [restrictCell, firstSite] using congrFun hzero (firstSite q hq)
  have h₁ : u 1 = 0 := by
    simpa [restrictCell] using congrFun hzero (⟨1, by omega⟩ : Fin q)
  exact hu.2.1 (two_zeros hu.1 1 h₁ (by simpa using h₀))

/-- A fibre eigenvector supplies precisely the values of its recurrence solution on the base
cell. -/
theorem solution_agrees_cell {E : ℂ} {w u : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (v : Fin q → ℂ) (hu : IsSolution E w u)
    (h₀ : u 0 = v (firstSite q hq)) (h₁ : u (-1) = z⁻¹ * v (lastSite q hq))
    (heig : fibreMatrix w q hq z *ᵥ v = E • v) :
    ∀ (n : ℕ) (hn : n < q), u n = v ⟨n, hn⟩ := by
  rw [fibreMatrix_mulVec] at heig
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simpa [firstSite] using h₀
    | succ n =>
      have hnq : n < q := by omega
      have hin := ih n (by omega) hnq
      have hleft : leftHop q hq z v ⟨n, hnq⟩ = u ((n : ℤ) - 1) := by
        unfold leftHop
        split
        · rename_i hn0
          change 0 < n at hn0
          have hp := ih (n - 1) (by omega) (by omega)
          have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          simpa only [hc] using hp.symm
        · rename_i hn0
          change ¬0 < n at hn0
          have hnzero : n = 0 := by omega
          simpa [hnzero] using h₁.symm
      have hrow := congrFun heig ⟨n, hnq⟩
      change rightHop q hq z v ⟨n, hnq⟩ + leftHop q hq z v ⟨n, hnq⟩ +
        w n * v ⟨n, hnq⟩ = E * v ⟨n, hnq⟩ at hrow
      have hright : rightHop q hq z v ⟨n, hnq⟩ = v ⟨n + 1, hn⟩ := by
        simp [rightHop, hn]
      rw [hright, hleft, ← hin] at hrow
      change u ((n : ℤ) + 1) = v ⟨n + 1, hn⟩
      rw [hu n]
      linear_combination -hrow

/-- Every finite fibre eigenvector produces a transfer multiplier. -/
theorem fibre_eigenvector_isMultiplier {E : ℂ} {w : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hz : z ≠ 0) (v : Fin q → ℂ) (hv : v ≠ 0)
    (heig : fibreMatrix w q hq z *ᵥ v = E • v) : IsMultiplier E w q z := by
  obtain ⟨u, hu, h₀, h₁⟩ := solution_exists E w 0 (v (firstSite q hq))
    (z⁻¹ * v (lastSite q hq))
  simp only [zero_sub] at h₁
  have hcell := solution_agrees_cell hq v hu h₀ (by simpa using h₁) heig
  have hu_ne : u ≠ 0 := by
    intro hzero
    apply hv
    ext i
    rw [← hcell i.val i.isLt, hzero]
    rfl
  refine ⟨state u 0, state_ne_zero hu hu_ne 0, ?_⟩
  have hp := state_propagation hu 0 q
  simp only [zero_add] at hp
  change blockProduct E w 0 q *ᵥ state u 0 = z • state u 0
  rw [← hp]
  have hq1 : q - 1 < q := by omega
  have hq2 : q - 2 < q := by omega
  have hc1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hc2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have hvlast : u ((q : ℤ) - 1) = v (lastSite q hq) := by
    simpa only [hc1, lastSite] using hcell (q - 1) hq1
  have hseam : u ((q : ℤ) - 1) = z * u (-1) := by
    rw [hvlast, h₁]
    field_simp
  have hright : u q = z * u 0 := by
    rw [fibreMatrix_mulVec] at heig
    have hrow := congrFun heig (lastSite q hq)
    change rightHop q hq z v (lastSite q hq) + leftHop q hq z v (lastSite q hq) +
      w (q - 1 : ℕ) * v (lastSite q hq) = E * v (lastSite q hq) at hrow
    have hr : rightHop q hq z v (lastSite q hq) = z * v (firstSite q hq) := by
      unfold rightHop
      rw [dif_neg (show ¬ (lastSite q hq).val + 1 < q by
        simp only [lastSite]
        omega)]
    have hl : leftHop q hq z v (lastSite q hq) = u ((q : ℤ) - 2) := by
      unfold leftHop
      rw [dif_pos (show 0 < (lastSite q hq).val by
        simp only [lastSite]
        omega)]
      simp only [lastSite]
      have he : q - 1 - 1 = q - 2 := by omega
      simpa only [he, hc2] using (hcell (q - 2) hq2).symm
    rw [hr, hl, ← h₀, ← hvlast, hc1] at hrow
    have hrec := hu ((q : ℤ) - 1)
    have he1 : (q : ℤ) - 1 + 1 = q := by omega
    have he2 : (q : ℤ) - 1 - 1 = (q : ℤ) - 2 := by omega
    rw [he1, he2] at hrec
    linear_combination hrec - hrow
  ext i
  fin_cases i
  · simpa [state] using hright
  · simpa [state] using hseam

/-- Exact finite-fibre / Bloch / transfer correspondence for every periodic potential. -/
theorem fibre_eigenvalue_iff_bloch (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (hq : 2 ≤ q)
    (z : ℂ) (hz : z ≠ 0) (hw : ∀ n : ℤ, w (n + q) = w n) :
    (∃ v : Fin q → ℂ, v ≠ 0 ∧ fibreMatrix w q hq z *ᵥ v = E • v) ↔
      ∃ u : ℤ → ℂ, IsBlochSolution E w q z u := by
  constructor
  · rintro ⟨v, hv, heig⟩
    exact (isMultiplier_iff_exists_bloch E w q z hw).mp
      (fibre_eigenvector_isMultiplier hq hz v hv heig)
  · rintro ⟨u, hu⟩
    exact ⟨restrictCell q u, bloch_restrict_ne_zero hq hu,
      bloch_restrict_eigenvector hq hz hu⟩

/-- A finite Bloch fibre has an energy eigenvalue exactly at the corresponding trace level. -/
theorem fibre_eigenvalue_iff_discriminant (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (hq : 2 ≤ q)
    (φ : ℝ) (hw : ∀ n : ℤ, w (n + q) = w n) :
    (∃ v : Fin q → ℂ, v ≠ 0 ∧
      fibreMatrix w q hq (Complex.exp ((φ : ℂ) * Complex.I)) *ᵥ v = E • v) ↔
      discriminant E w q = (2 * Real.cos φ : ℝ) :=
  (fibre_eigenvalue_iff_bloch E w q hq _ (Complex.exp_ne_zero _) hw).trans
    (exists_bloch_exp_iff E w q φ hw)

end AubryAndre.Fibre

