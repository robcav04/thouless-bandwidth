import HarperSquare.RowProofs.Unitary

noncomputable section
open Matrix
namespace HarperSquare.RowProofs

theorem weighted_swap_false (f : Flux) (σ : Equiv.Perm (Fin f.q))
    (w : Fin f.q → ℂ) (v : EndVector f) (j : Fin f.q) :
    (swap f (weightedPermutation σ w)).mulVec v (false,σ j) = w j*v (true,j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    swap, weightedPermutation, σ.injective.eq_iff, ite_mul]

theorem weighted_swap_true (f : Flux) (σ : Equiv.Perm (Fin f.q))
    (w : Fin f.q → ℂ) (v : EndVector f) (j : Fin f.q) :
    (swap f (weightedPermutation σ w)).mulVec v (true,j) = star (w j)*v (false,σ j) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    swap, weightedPermutation, Matrix.conjTranspose_apply, apply_ite, ite_mul]

theorem weighted_pulse_false (f : Flux) (σ : Equiv.Perm (Fin f.q))
    (w : Fin f.q → ℂ) (k : ℝ) (v : EndVector f) (j : Fin f.q) :
    (pulse f (weightedPermutation σ w) k).mulVec v (false,σ j) =
      (Real.cos (k/2):ℂ)*v (false,σ j) +
        (Real.sin (k/2):ℂ)*Complex.I*w j*v (true,j) := by
  simp [pulse, Matrix.add_mulVec, Matrix.smul_mulVec, weighted_swap_false,
    Pi.add_apply, Pi.smul_apply, mul_assoc]

theorem weighted_pulse_true (f : Flux) (σ : Equiv.Perm (Fin f.q))
    (w : Fin f.q → ℂ) (k : ℝ) (v : EndVector f) (j : Fin f.q) :
    (pulse f (weightedPermutation σ w) k).mulVec v (true,j) =
      (Real.cos (k/2):ℂ)*v (true,j) +
        (Real.sin (k/2):ℂ)*Complex.I*star (w j)*v (false,σ j) := by
  simp [pulse, Matrix.add_mulVec, Matrix.smul_mulVec, weighted_swap_true,
    Pi.add_apply, Pi.smul_apply, mul_assoc]

def localPulse (k : ℝ) (y : ℂ) : Mat₂ ℂ :=
  let c : ℂ := Real.cos (k/2)
  let s : ℂ := Real.sin (k/2)
  !![c^2-s^2/y, Complex.I*c*s*(1+y);
    Complex.I*c*s*(1+y⁻¹), c^2-s^2*y]

theorem localPulse_normalized (k : ℝ) (hk : Real.sin k ≠ 0) (y : ℂ) :
    localPulse k y = (1+(rapidity k:ℂ)^2)⁻¹ •
      !![(rapidity k:ℂ)^2-y⁻¹, Complex.I*(rapidity k:ℂ)*(1+y);
        Complex.I*(rapidity k:ℂ)*(1+y⁻¹), (rapidity k:ℂ)^2-y] := by
  let c : ℂ := Real.cos (k/2)
  let s : ℂ := Real.sin (k/2)
  have hsR : Real.sin (k/2) ≠ 0 := by
    intro h
    apply hk
    rw [show k=2*(k/2) by ring, Real.sin_two_mul, h]
    ring
  have hs : s ≠ 0 := by
    change (Real.sin (k/2):ℂ) ≠ 0
    exact_mod_cast hsR
  have hsum : c^2+s^2 = 1 := by
    change (Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2 = 1
    exact_mod_cast Real.cos_sq_add_sin_sq (k/2)
  have hu : (rapidity k:ℂ) = c/s := by simp [rapidity,c,s]
  have hscale : (1+(c/s)^2)⁻¹ = s^2 := by
    apply inv_eq_of_mul_eq_one_left
    field_simp [hs]
    linear_combination hsum
  have hcu : s^2*(c/s)^2 = c^2 := by field_simp [hs]
  have hcs : s^2*(c/s) = c*s := by field_simp [hs] <;> ring
  rw [hu,hscale]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [localPulse, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · change c^2-s^2/y = s^2*((c/s)^2-y⁻¹)
    simp only [div_eq_mul_inv]
    linear_combination -hcu
  · change Complex.I*c*s*(1+y) = s^2*(Complex.I*(c/s)*(1+y))
    linear_combination -Complex.I*(1+y)*hcs
  · change Complex.I*c*s*(1+y⁻¹) = s^2*(Complex.I*(c/s)*(1+y⁻¹))
    linear_combination -Complex.I*(1+y⁻¹)*hcs
  · change c^2-s^2*y = s^2*((c/s)^2-y)
    linear_combination -hcu

theorem cutEast_weighted (f : Flux) : cutEast f =
    weightedPermutation (finRotate f.q) (fun _ => 1) := by
  ext i j
  simp [cutEast, weightedPermutation, ← rotate_val j, Fin.ext_iff]

theorem cutNorth_weighted (f : Flux) : cutNorth f =
    weightedPermutation (finRotate f.q) (fun j => -omega f^(-((j.val:ℤ)+1))) := by
  ext i j
  simp [cutNorth, weightedPermutation, ← rotate_val j, Fin.ext_iff]

theorem site_swap_action (f : Flux) (v : EndVector f) (b : Bool) (j : Fin f.q) :
    (swap f 1).mulVec v (b,j) = v (!b,j) := by
  classical
  cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      swap, Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul]

theorem cut_local_action (f : Flux) (k : ℝ) (v : EndVector f) (j : Fin f.q) :
    let y := -omega f^(-((j.val:ℤ)+1))
    let P := localPulse k y
    (reflectingTick f k).mulVec v (false,finRotate f.q j) =
      P 0 0*(-Complex.I*v (true,finRotate f.q j)) + P 0 1*(-Complex.I*v (false,j)) ∧
    (reflectingTick f k).mulVec v (true,j) =
      P 1 0*(-Complex.I*v (true,finRotate f.q j)) + P 1 1*(-Complex.I*v (false,j)) := by
  have hy : ‖-omega f^(-((j.val:ℤ)+1))‖ = 1 := by simp [norm_zpow, omega_norm_one]
  have hstar : (starRingEnd ℂ) (-omega f^(-((j.val:ℤ)+1))) =
      (-omega f^(-((j.val:ℤ)+1)))⁻¹ := star_eq_inv_of_norm_one _ hy
  unfold reflectingTick
  rw [cutEast_weighted, cutNorth_weighted]
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  simp only [weighted_pulse_false, weighted_pulse_true, Pi.smul_apply, smul_eq_mul,
    site_swap_action, Bool.not_false, Bool.not_true, map_one]
  dsimp [localPulse]
  rw [hstar]
  constructor <;> ring_nf <;> simp [Complex.I_sq, pow_succ] <;> ring

def reverseSite (f : Flux) (n : ℕ) : Fin f.q :=
  ⟨(f.q-n)%f.q, Nat.mod_lt _ f.q_pos⟩

theorem reverseSite_zero (f : Flux) : reverseSite f 0 = ⟨0,f.q_pos⟩ := by
  apply Fin.ext
  simp [reverseSite]

theorem reverseSite_step (f : Flux) (n : ℕ) (hn : n < f.q) :
    finRotate f.q (reverseSite f (n+1)) = reverseSite f n ∧
    -omega f^(-(((reverseSite f (n+1)).val:ℤ)+1)) = -omega f^n ∧
    (reverseSite f (n+1) = ⟨0,f.q_pos⟩ ↔ n+1 = f.q) := by
  have hv : (reverseSite f (n+1)).val = f.q-(n+1) := by
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (reverseSite f (n+1)).val+1 = f.q-n := by rw [hv]; omega
  refine ⟨?_,?_,?_⟩
  · apply Fin.ext
    rw [rotate_val, hadd]
    rfl
  · congr 1
    have he : -(((reverseSite f (n+1)).val:ℤ)+1) = -((f.q-n:ℕ):ℤ) := by
      have hc : ((reverseSite f (n+1)).val:ℤ)+1 = ((f.q-n:ℕ):ℤ) := by exact_mod_cast hadd
      omega
    rw [he, _root_.zpow_neg, zpow_natCast, omega_complement f n hn.le, inv_inv]
  · rw [Fin.ext_iff]
    change (reverseSite f (n+1)).val = 0 ↔ _
    rw [hv]
    omega

theorem cleared_ordered_action (A : ℕ → Mat₂ ℂ) (d : ℕ → ℂ)
    (v : ℕ → Fin 2 → ℂ) (n : ℕ)
    (h : ∀ j < n, d j • v (j+1) = (A j).mulVec (v j)) :
    (∏ j ∈ Finset.range n, d j) • v n = (ordered A n).mulVec (v 0) := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered, ← Matrix.mulVec_mulVec, ← ih (fun j hj => h j (by omega)),
      Matrix.mulVec_smul, ← h n (by omega), smul_smul, Finset.prod_range_succ]

end HarperSquare.RowProofs
