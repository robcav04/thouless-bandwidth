import HarperSquare.ProveWalk.EvenTraceGrowth
import HarperSquare.ProveFlow.Channels
import Mathlib.Analysis.Asymptotics.Defs

/-! Proposition 7.3 Step 1: the scaled rows are affine in v².
Their finite product has a polynomial trace, so subtracting its value at
zero leaves v² times a polynomial. This gives the displayed O(A^(q-2)). -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Matrix Polynomial Asymptotics
namespace HarperSquare.PoissonSteps
open ProveWalk ProveFlow

def largeRowPolynomial (f : Flux) (z : ℂ) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  !![(1+X)*C z⁻¹,1-C (omega f^j*(-1))*X;
     1-C ((omega f^j*(-1))⁻¹)*X,(1+X)*C z]

theorem largeRowPolynomial_eval (f : Flux) (z v : ℂ) (j : ℕ) :
    (largeRowPolynomial f z j).map (evalRingHom (v^2)) = largeURow f z j v := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [largeRowPolynomial,largeURow,div_eq_mul_inv]

theorem scaled_trace_polynomial_remainder (f : Flux) (z : ℂ) (hz : z≠0) :
    ∃ Q : Polynomial ℂ, ∀ v : ℂ,
      (ordered (largeURow f z · v) f.q).trace = (z+z⁻¹)^f.q+v^2*Q.eval (v^2) := by
  let p := (polyOrdered (largeRowPolynomial f z) f.q).trace
  have he (v : ℂ) : p.eval (v^2) = (ordered (largeURow f z · v) f.q).trace := by
    have hh := polyOrdered_eval (largeRowPolynomial f z) f.q (v^2)
    rw [show (fun j => (largeRowPolynomial f z j).map (evalRingHom (v^2))) =
      (fun j => largeURow f z j v) from funext (largeRowPolynomial_eval f z v)] at hh
    have ht := congrArg Matrix.trace hh
    simpa only [p,Matrix.trace_fin_two,Matrix.map_apply,map_add,coe_evalRingHom,eval_add] using ht
  have h0 : p.eval 0=(z+z⁻¹)^f.q := by
    simpa only [zero_pow (by decide : 2≠0),largeURow_zero,
      ordered_rank_one_trace z hz f.q f.q_pos] using he 0
  have hd : X ∣ p-C (p.eval 0) := by
    rw [X_dvd_iff]; simp [coeff_zero_eq_eval_zero]
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,fun v => ?_⟩
  have hh := congrArg (Polynomial.eval (v^2)) hQ
  simp only [eval_sub,eval_C,eval_mul,eval_X] at hh
  rw [he,h0] at hh
  linear_combination hh

theorem imaginary_trace_remainder (f : Flux) (hq : Even f.q) (z : ℂ) (hz : z≠0) :
    (fun A : ℝ => D f (Complex.I*(A:ℂ)) z-
      (Complex.I*(A:ℂ))^f.q*(z+z⁻¹)^f.q) =O[atTop]
      (fun A : ℝ => A^(f.q-2)) := by
  obtain ⟨Q,hQ⟩ := scaled_trace_polynomial_remainder f z hz
  have hq2 : 2≤f.q := by obtain ⟨k,hk⟩ := hq; have := f.q_pos; omega
  have he (u : ℂ) (hu : u≠0) : D f u z-u^f.q*(z+z⁻¹)^f.q =
      u^(f.q-2)*Q.eval (u⁻¹^2) := by
    have hs : (ordered (largeURow f z · u⁻¹) f.q).trace = u⁻¹^f.q*D f u z := by
      rw [show (fun j => largeURow f z j u⁻¹) =
        (fun j => u⁻¹ • Frow f u z (-1) j) from
        funext (fun j => (largeURow_scaling f u z hu hz j).symm),ordered_scaled_trace]
      rfl
    have hh := hQ u⁻¹
    rw [hs] at hh
    have huq : u^f.q=u^(f.q-2)*u^2 := by rw [←pow_add,Nat.sub_add_cancel hq2]
    have hiq : u^f.q*u⁻¹^f.q=1 := by rw [←mul_pow,mul_inv_cancel₀ hu,one_pow]
    have hi2 : u^f.q*u⁻¹^2=u^(f.q-2) := by
      rw [huq,mul_assoc,←mul_pow,mul_inv_cancel₀ hu,one_pow,mul_one]
    have hm := congrArg (fun a : ℂ => u^f.q*a) hh
    simp only [mul_add] at hm
    rw [←mul_assoc,hiq,one_mul,←mul_assoc,hi2] at hm
    linear_combination hm
  have hv : Tendsto (fun A : ℝ => (Complex.I*(A:ℂ))⁻¹^2) atTop (𝓝 (0:ℂ)) := by
    have hi : Tendsto (fun A : ℝ => (Complex.I*(A:ℂ))⁻¹) atTop (𝓝 (0:ℂ)) := by
      simpa only [_root_.mul_inv_rev,zero_mul] using complex_inv_atTop_zero.mul_const Complex.I⁻¹
    simpa using hi.pow 2
  have hbound : ∀ᶠ A : ℝ in atTop, ‖Q.eval ((Complex.I*(A:ℂ))⁻¹^2)‖ ≤ ‖Q.eval 0‖+1 := by
    have ht := (Q.continuous.norm.tendsto 0).comp hv
    exact (ht.eventually (gt_mem_nhds (by linarith : ‖Q.eval 0‖<‖Q.eval 0‖+1))).mono (fun _ h => h.le)
  apply IsBigO.of_bound (‖Q.eval 0‖+1)
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with A hB hA
  rw [he _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne')),
    norm_mul,norm_pow,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hA,one_mul,Real.norm_eq_abs,abs_pow,abs_of_pos hA]
  nlinarith [pow_nonneg hA.le (f.q-2)]

end HarperSquare.PoissonSteps
