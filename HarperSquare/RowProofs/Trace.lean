import HarperSquare.RowProofs.Algebra
import HarperSquare.EnergyPeriodic.Chambers

noncomputable section
open Matrix LaurentPolynomial
namespace HarperSquare.RowProofs

abbrev LP := LaurentPolynomial ℂ

def traceRow (ω u z : ℂ) (j : ℕ) : Mat₂ LP :=
  !![C ((u+u⁻¹)/z), C u - AddMonoidAlgebra.single 1 (ω^j/u);
    C u - AddMonoidAlgebra.single (-1) ((ω^j)⁻¹/u), C ((u+u⁻¹)*z)]

def traceProduct (ω u z : ℂ) (m : ℕ) : ℕ → Mat₂ LP
  | 0 => 1
  | n+1 => traceRow ω u z (m+n)*traceProduct ω u z m n

theorem traceProduct_coeff0 (ω u z : ℂ) (m k : ℕ) (j : Fin 2) (n : ℤ) :
    (traceProduct ω u z m (k+1) 0 j).coeff n =
      ((u+u⁻¹)/z)*(traceProduct ω u z m k 0 j).coeff n +
      u*(traceProduct ω u z m k 1 j).coeff n -
      (ω^(m+k)/u)*(traceProduct ω u z m k 1 j).coeff (n-1) := by
  simp only [traceProduct, traceRow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  simp only [sub_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply]
  simp only [show ∀ a : ℂ, C a = AddMonoidAlgebra.single 0 a from fun _ => rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
  ring

theorem traceProduct_coeff1 (ω u z : ℂ) (m k : ℕ) (j : Fin 2) (n : ℤ) :
    (traceProduct ω u z m (k+1) 1 j).coeff n =
      u*(traceProduct ω u z m k 0 j).coeff n -
      ((ω^(m+k))⁻¹/u)*(traceProduct ω u z m k 0 j).coeff (n+1) +
      ((u+u⁻¹)*z)*(traceProduct ω u z m k 1 j).coeff n := by
  simp only [traceProduct, traceRow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  simp only [sub_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply]
  simp only [show ∀ a : ℂ, C a = AddMonoidAlgebra.single 0 a from fun _ => rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
    sub_eq_add_neg, add_comm, add_zero]

theorem traceProduct_bound (ω u z : ℂ) (m k : ℕ) (i j : Fin 2) (n : ℤ)
    (hn : n < -(k:ℤ) ∨ (k:ℤ) < n) :
    (traceProduct ω u z m k i j).coeff n = 0 := by
  induction k generalizing i j n with
  | zero =>
    have hn0 : n ≠ 0 := by omega
    fin_cases i <;> fin_cases j <;>
      simp [traceProduct, hn0, Ne.symm hn0, ← LaurentPolynomial.T_zero]
  | succ k ih =>
    fin_cases i
    · change (traceProduct ω u z m (k+1) 0 j).coeff n = 0
      rw [traceProduct_coeff0, ih 0 j n (by omega), ih 1 j n (by omega),
        ih 1 j (n-1) (by omega)]
      ring
    · change (traceProduct ω u z m (k+1) 1 j).coeff n = 0
      rw [traceProduct_coeff1, ih 0 j n (by omega), ih 0 j (n+1) (by omega),
        ih 1 j n (by omega)]
      ring

theorem traceProduct_top_lower (ω u z : ℂ) (m k : ℕ) (j : Fin 2) :
    (traceProduct ω u z m (k+1) 1 j).coeff ((k+1:ℕ):ℤ) = 0 := by
  rw [traceProduct_coeff1, traceProduct_bound ω u z m k 0 j _ (by omega),
    traceProduct_bound ω u z m k 0 j _ (by omega),
    traceProduct_bound ω u z m k 1 j _ (by omega)]
  ring

theorem traceProduct_bottom_upper (ω u z : ℂ) (m k : ℕ) (j : Fin 2) :
    (traceProduct ω u z m (k+1) 0 j).coeff (-((k+1:ℕ):ℤ)) = 0 := by
  rw [traceProduct_coeff0, traceProduct_bound ω u z m k 0 j _ (by omega),
    traceProduct_bound ω u z m k 1 j _ (by omega),
    traceProduct_bound ω u z m k 1 j _ (by omega)]
  ring

theorem traceProduct_top_trace (ω u z : ℂ) (m k : ℕ) :
    (traceProduct ω u z m (k+1)).trace.coeff ((k+1:ℕ):ℤ) = 0 := by
  rw [Matrix.trace_fin_two]
  change (traceProduct ω u z m (k+1) 0 0).coeff ((k+1:ℕ):ℤ) +
    (traceProduct ω u z m (k+1) 1 1).coeff ((k+1:ℕ):ℤ) = 0
  rw [traceProduct_top_lower, traceProduct_coeff0,
    traceProduct_bound ω u z m k 0 0 _ (by omega),
    traceProduct_bound ω u z m k 1 0 _ (by omega)]
  have ht : (traceProduct ω u z m k 1 0).coeff k = 0 := by
    cases k with
    | zero => simp [traceProduct]
    | succ k => exact traceProduct_top_lower ω u z m k 0
  simp only [show ((k+1:ℕ):ℤ)-1 = k by omega, ht]
  ring

theorem traceProduct_bottom_trace (ω u z : ℂ) (m k : ℕ) :
    (traceProduct ω u z m (k+1)).trace.coeff (-((k+1:ℕ):ℤ)) = 0 := by
  rw [Matrix.trace_fin_two]
  change (traceProduct ω u z m (k+1) 0 0).coeff (-((k+1:ℕ):ℤ)) +
    (traceProduct ω u z m (k+1) 1 1).coeff (-((k+1:ℕ):ℤ)) = 0
  rw [traceProduct_bottom_upper, traceProduct_coeff1,
    traceProduct_bound ω u z m k 0 1 _ (by omega),
    traceProduct_bound ω u z m k 1 1 _ (by omega)]
  have ht : (traceProduct ω u z m k 0 1).coeff (-(k:ℤ)) = 0 := by
    cases k with
    | zero => simp [traceProduct]
    | succ k => exact traceProduct_bottom_upper ω u z m k 1
  simp only [show -((k+1:ℕ):ℤ)+1 = -(k:ℤ) by omega, ht]
  ring

theorem traceProduct_right (ω u z : ℂ) (m n : ℕ) :
    traceProduct ω u z m (n+1) = traceProduct ω u z (m+1) n * traceRow ω u z m := by
  induction n with
  | zero => simp [traceProduct]
  | succ n ih =>
    change traceRow ω u z (m+(n+1))*traceProduct ω u z m (n+1) =
      (traceRow ω u z ((m+1)+n)*traceProduct ω u z (m+1) n)*traceRow ω u z m
    rw [ih]
    rw [show m+(n+1) = (m+1)+n by omega, mul_assoc]

theorem traceProduct_rotate (ω : ℂˣ) (u z : ℂ) (m n : ℕ) :
    (traceProduct ω u z m n).map (AubryAndre.Chambers.rotate ω) =
      traceProduct ω u z (m+1) n := by
  have hsingle (c : ℂ) (n : ℤ) :
      AubryAndre.Chambers.rotate ω (AddMonoidAlgebra.single n c) =
        AddMonoidAlgebra.single n (c*((ω^n:ℂˣ):ℂ)) := by
    rw [show AddMonoidAlgebra.single n c = C c*T n from single_eq_C_mul_T c n,
      AubryAndre.Chambers.rotate_monomial, ← single_eq_C_mul_T]
  have hc (c : ℂ) : AubryAndre.Chambers.rotate ω (C c) = C c := by
    simpa using AubryAndre.Chambers.rotate_monomial ω c 0
  induction n with
  | zero => simp [traceProduct]
  | succ n ih =>
    rw [traceProduct, Matrix.map_mul, ih, traceProduct]
    congr 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [traceRow, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hc _
    · change AubryAndre.Chambers.rotate ω (C u-AddMonoidAlgebra.single 1 ((ω:ℂ)^(m+n)/u)) =
        C u-AddMonoidAlgebra.single 1 ((ω:ℂ)^((m+1)+n)/u)
      rw [map_sub, hc, hsingle]
      have hcoef : ((ω:ℂ)^(m+n)/u)*((ω^(1:ℤ):ℂˣ):ℂ) = (ω:ℂ)^((m+1)+n)/u := by
        simp [pow_succ, pow_add, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      rw [hcoef]
    · change AubryAndre.Chambers.rotate ω (C u-AddMonoidAlgebra.single (-1) (((ω:ℂ)^(m+n))⁻¹/u)) =
        C u-AddMonoidAlgebra.single (-1) (((ω:ℂ)^((m+1)+n))⁻¹/u)
      rw [map_sub, hc, hsingle]
      have hcoef : (((ω:ℂ)^(m+n))⁻¹/u)*((ω^(-1:ℤ):ℂˣ):ℂ) =
          ((ω:ℂ)^((m+1)+n))⁻¹/u := by
        simp [pow_succ, pow_add, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      rw [hcoef]
    · exact hc _

theorem traceProduct_invariant (f : Flux) (u z : ℂ) :
    AubryAndre.Chambers.rotate (Units.mk0 (omega f) (omega_ne_zero f))
      (traceProduct (omega f) u z 0 f.q).trace =
        (traceProduct (omega f) u z 0 f.q).trace := by
  let ω : ℂˣ := Units.mk0 (omega f) (omega_ne_zero f)
  rw [AddMonoidHom.map_trace]
  change ((traceProduct (ω:ℂ) u z 0 f.q).map
    (AubryAndre.Chambers.rotate ω)).trace = _
  rw [traceProduct_rotate ω, zero_add]
  change (traceProduct (omega f) u z 1 f.q).trace = _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt f.q_pos)
  rw [hn, traceProduct, traceProduct_right]
  have hrow : traceRow (omega f) u z (1+n) = traceRow (omega f) u z 0 := by
    simp [traceRow, show 1+n = f.q by omega, (omega_primitive f).pow_eq_one]
  rw [hrow, Matrix.trace_mul_comm]

theorem traceProduct_constant (f : Flux) (u z : ℂ) :
    (traceProduct (omega f) u z 0 f.q).trace =
      C ((traceProduct (omega f) u z 0 f.q).trace.coeff 0) := by
  let p := (traceProduct (omega f) u z 0 f.q).trace
  let ω : ℂˣ := Units.mk0 (omega f) (omega_ne_zero f)
  have hb : ∀ n : ℤ, n < -(f.q:ℤ) ∨ (f.q:ℤ) < n → p.coeff n = 0 := by
    intro n hn
    dsimp only [p]
    rw [Matrix.trace_fin_two]
    change (traceProduct (omega f) u z 0 f.q 0 0).coeff n +
      (traceProduct (omega f) u z 0 f.q 1 1).coeff n = 0
    rw [traceProduct_bound (omega f) u z 0 f.q 0 0 n hn,
      traceProduct_bound (omega f) u z 0 f.q 1 1 n hn, add_zero]
  have hr : ∀ n : ℤ, ((ω^n:ℂˣ):ℂ) = 1 → (f.q:ℤ) ∣ n := by
    intro n hn
    apply ((omega_primitive f).zpow_eq_one_iff_dvd n).mp
    simpa [ω] using hn
  have hm := AubryAndre.Chambers.three_modes_of_rotation ω p f.q f.q_pos hr
    (traceProduct_invariant f u z) hb
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt f.q_pos)
  have ht : p.coeff f.q = 0 := by
    simpa [p, hn] using traceProduct_top_trace (omega f) u z 0 n
  have hl : p.coeff (-(f.q:ℤ)) = 0 := by
    simpa [p, hn] using traceProduct_bottom_trace (omega f) u z 0 n
  simpa only [ht, hl, map_zero, zero_mul, add_zero] using hm

theorem traceProduct_eval (f : Flux) (u z : ℂ) (Y : ℂˣ) (n : ℕ) :
    (traceProduct (omega f) u z 0 n).map (eval₂ (RingHom.id ℂ) Y) =
      ordered (Frow f u z Y) n := by
  induction n with
  | zero => simp [traceProduct, ordered]
  | succ n ih =>
    rw [traceProduct, Matrix.map_mul, ih, ordered]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceRow, Frow, rowOver, Matrix.map_apply,
        show ∀ a : ℂ, (AddMonoidAlgebra.single (1:ℤ) a : LP) = C a*T 1 from
          fun a => single_eq_C_mul_T a 1,
        show ∀ a : ℂ, (AddMonoidAlgebra.single (-1:ℤ) a : LP) = C a*T (-1) from
          fun a => single_eq_C_mul_T a (-1), div_eq_mul_inv, mul_assoc, mul_left_comm]
      <;> ring

theorem transfer_trace_constant (f : Flux) (u z Y : ℂ) (hY : Y ≠ 0) :
    (transfer f u z Y).trace = D f u z := by
  have he (Z : ℂˣ) : (transfer f u z Z).trace =
      (traceProduct (omega f) u z 0 f.q).trace.coeff 0 := by
    have h := congrArg (eval₂ (RingHom.id ℂ) Z) (traceProduct_constant f u z)
    rw [AddMonoidHom.map_trace, traceProduct_eval] at h
    simpa [transfer] using h
  exact (he (Units.mk0 Y hY)).trans (he (Units.mk0 (-1) (by norm_num))).symm

end HarperSquare.RowProofs
