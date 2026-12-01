import HarperSquare.Energy

noncomputable section
open Matrix Finset
namespace HarperSquare.LayerProofs

def exchangeCore {F : Type*} [Field F] (ω ι : F) (j : ℕ) : Mat₂ F :=
  !![0, ι; -ι*ω^(-(j:ℤ)), 0]

theorem exchange_row {F : Type*} [Field F] (ω ι z : F)
    (hω : ω ≠ 0) (hι : ι^2 = -1) (j : ℕ) :
    rowOver ω ι z (-1) j = (1-ω^j) • exchangeCore ω ι j := by
  have hi : ι⁻¹ = -ι := inv_eq_of_mul_eq_one_right (by linear_combination -hι)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rowOver, exchangeCore, hi, div_eq_mul_inv, _root_.zpow_neg] <;>
      (try simp only [inv_pow]) <;> field_simp [hω] <;> ring

theorem ordered_scalar {F : Type*} [Field F] (a : ℕ → F) (A : ℕ → Mat₂ F) (n : ℕ) :
    ordered (fun j => a j • A j) n = (∏ j ∈ range n, a j) • ordered A n := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    simp [ordered, ih, prod_range_succ, smul_smul, mul_comm]

theorem core_pair {F : Type*} [Field F] (ω ι : F) (hι : ι^2 = -1) (j : ℕ) :
    exchangeCore ω ι (j+1) * exchangeCore ω ι j =
      !![ω^(-(j:ℤ)), 0; 0, ω^(-((j+1:ℕ):ℤ))] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [exchangeCore, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
    dsimp <;> simp only [mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination -(ω^(-(j:ℤ)))*hι
  · linear_combination -(ω^(-((j:ℤ)+1)))*hι

theorem core_even {F : Type*} [Field F] (ω ι : F) (hω : ω ≠ 0)
    (hι : ι^2 = -1) (m : ℕ) :
    ordered (fun j => exchangeCore ω ι (j+1)) (2*m) =
      !![ω^(-(m:ℤ)^2), 0; 0, ω^(-(m:ℤ)*((m:ℤ)+1))] := by
  induction m with
  | zero => ext a b; fin_cases a <;> fin_cases b <;> simp [ordered]
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [ordered, ← mul_assoc]
    rw [core_pair ω ι hι (2*m+1), ih]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      dsimp <;> simp only [mul_zero, zero_mul, add_zero, zero_add]
    · rw [← zpow_add₀ hω]
      congr 1
      ring
    · rw [← zpow_add₀ hω]
      congr 1
      ring

theorem core_odd {F : Type*} [Field F] (ω ι : F) (hω : ω ≠ 0)
    (hι : ι^2 = -1) (m : ℕ) :
    ordered (fun j => exchangeCore ω ι (j+1)) (2*m+1) =
      !![0, ι*ω^(-(m:ℤ)*((m:ℤ)+1)); -ι*ω^(-((m:ℤ)+1)^2), 0] := by
  rw [ordered, core_even ω ι hω hι m]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [exchangeCore, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    dsimp <;> simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [mul_assoc, ← zpow_add₀ hω]
  congr 2
  ring

theorem exchange_product {F : Type*} [Field F] (ω ι z : F)
    (hω : ω ≠ 0) (hι : ι^2 = -1) (n : ℕ) :
    ordered (fun j => rowOver ω ι z (-1) (j+1)) n =
      (∏ j ∈ range n, (1-ω^(j+1))) •
        ordered (fun j => exchangeCore ω ι (j+1)) n := by
  have he : (fun j => rowOver ω ι z (-1) (j+1)) =
      fun j => (1-ω^(j+1)) • exchangeCore ω ι (j+1) := by
    funext j
    exact exchange_row ω ι z hω hι (j+1)
  rw [he, ordered_scalar]

theorem open_exchange {F : Type*} [Field F] [CharZero F] (ω ι z : F) (q : ℕ)
    (hq : 0 < q) (hω : IsPrimitiveRoot ω q) (hι : ι^2 = -1) :
    openOver ω ι z q = ordered (fun j => exchangeCore ω ι (j+1)) (q-1) := by
  have hq' : q-1+1 = q := Nat.sub_add_cancel hq
  have hp := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := q-1) (μ := ω)
    (by simpa [hq'] using hω)
  have hp' : (∏ j ∈ range (q-1), (1-ω^(j+1))) = (q:F) := by
    simpa [← Nat.cast_add_one, hq'] using hp
  unfold openOver
  rw [exchange_product ω ι z (hω.ne_zero hq.ne') hι, hp', smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_smul]

end HarperSquare.LayerProofs
