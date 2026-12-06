import HarperSquare.EnergyPath
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Lemma 2.2, Steps 1–2: the corner minor is triangular at arbitrary
complex energy, and the link sensitivity follows by differentiating the
level equation. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology
namespace HarperSquare.ProveSite

def chain {R : Type*} [Zero R] (q : ℕ) (w : ℕ → R) : Matrix (Fin q) (Fin q) R :=
  fun i j => if j.val = i.val+1 then w j.val else if i.val = j.val+1 then w i.val else 0

theorem chain_corner {R : Type*} [CommRing R] (n : ℕ) (w : ℕ → R) (E : R) :
    (E • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) - chain (n+1) w).adjugate
      0 (Fin.last n) = ∏ j ∈ Finset.range n, w (j+1) := by
  let A := E • (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) - chain (n+1) w
  let B := A.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove
  have htri : B.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have h0 : ¬ i.val = j.val+1 := by omega
    have h1 : ¬ j.val+1 = i.val+1 := by omega
    have h2 : ¬ i.val = j.val+1+1 := by omega
    simp only [B, A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, chain,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h0, h1, h2, ite_false, mul_zero, sub_zero]
  have hdiag (i : Fin n) : B i i = -w (i.val+1) := by
    have h0 : ¬ i.val = i.val+1 := by omega
    simp only [B, A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, chain,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, h0, ite_false, ite_true, mul_zero, zero_sub]
  change A.adjugate 0 (Fin.last n) = _
  rw [adjugate_fin_succ_eq_det_submatrix]
  change (-1:R)^n * B.det = _
  rw [det_of_isLowerTriangular B htri]
  simp_rw [hdiag]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  exact Fin.prod_univ_eq_prod_range (fun j => w (j+1)) n

theorem chain_corner_all {R : Type*} [CommRing R]
    (q : ℕ) (hq : 0 < q) (w : ℕ → R) (E : R) :
    (E • (1 : Matrix (Fin q) (Fin q) R) - chain q w).adjugate
      ⟨0,hq⟩ ⟨q-1,by omega⟩ = ∏ j ∈ Finset.range (q-1), w (j+1) := by
  cases q with
  | zero => omega
  | succ n =>
    simpa only [Nat.add_sub_cancel, Fin.last, Fin.zero_eta] using chain_corner n w E

theorem level_link_sensitivity (f : Flux) (t E : ℝ)
    (hd : (P f).derivative.eval E ≠ 0)
    (e : ℝ → ℝ) (he : HasDerivAt e (deriv e (t/f.q)) (t/f.q))
    (h0 : e (t/f.q) = E)
    (hlevel : ∀ᶠ s in 𝓝 (t/f.q), (P f).eval (e s) = f.q*s) :
    |deriv e (t/f.q)| = rootWeight f E := by
  have hleft := ((P f).hasDerivAt (e (t/f.q))).comp (t/f.q) he
  rw [h0] at hleft
  have hright : HasDerivAt (fun s : ℝ => (f.q:ℝ)*s) (f.q:ℝ) (t/f.q) :=
    by simpa using (hasDerivAt_id (t/f.q)).const_mul (f.q:ℝ)
  have hmul : (P f).derivative.eval E * deriv e (t/f.q) = (f.q:ℝ) :=
    hleft.unique (hright.congr_of_eventuallyEq hlevel)
  have hder : deriv e (t/f.q) = (f.q:ℝ)/(P f).derivative.eval E := by
    apply (eq_div_iff hd).mpr
    simpa only [mul_comm] using hmul
  rw [hder, abs_div, abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

end HarperSquare.ProveSite
