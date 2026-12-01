import HarperSquare.ProveFlow.StopPolynomials
import HarperSquare.ProveFlow.RootBounds

noncomputable section
open Matrix Polynomial Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

/-- Passing to a limiting monic tick polynomial is a finite coefficient sum,
so no theorem about a globally chosen ordering of roots is needed. -/
theorem polynomial_eval_tendsto_of_coeff {α : Type*} {l : Filter α}
    (p : α → Polynomial ℂ) (p₀ : Polynomial ℂ) (N : ℕ)
    (hp : ∀ᶠ a in l, (p a).natDegree ≤ N) (hp₀ : p₀.natDegree ≤ N)
    (hc : ∀ i ≤ N, Tendsto (fun a => (p a).coeff i) l (𝓝 (p₀.coeff i)))
    (z : α → ℂ) (z₀ : ℂ) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun a => (p a).eval (z a)) l (𝓝 (p₀.eval z₀)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp₀)]
  have hs : Tendsto (fun a => ∑ i ∈ Finset.range (N+1), (p a).coeff i*(z a)^i) l
      (𝓝 (∑ i ∈ Finset.range (N+1), p₀.coeff i*z₀^i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact (hc i (by have := Finset.mem_range.mp hi; omega)).mul (hz.pow i)
  apply hs.congr'
  filter_upwards [hp] with a ha
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ha) (z a)).symm

theorem sphere_limit_value {α : Type*} {l : Filter α} (z : α → ℂ) (p : OnePoint ℂ)
    (hp : p ≠ ∞) (hlim : Tendsto (fun a => (z a : OnePoint ℂ)) l (𝓝 p)) :
    Tendsto z l (𝓝 (sphereValue p)) := by
  exact (sphereValue_continuousAt p hp).tendsto.comp hlim

def normalizedTickStopPolynomial (f : Flux) (x : ℝ) (v : ℂ) : Polynomial ℂ :=
  C (((1+v^2)^f.q)⁻¹)*tickStopPolynomial f x v

theorem normalizedTickStopPolynomial_degree (f : Flux) (x : ℝ) (v : ℂ) :
    (normalizedTickStopPolynomial f x v).natDegree ≤ 2*f.q :=
  (Polynomial.natDegree_C_mul_le _ _).trans (tickStopPolynomial_degree_top f x v).1

theorem normalizedTickStopPolynomial_monic (f : Flux) (x : ℝ) (v : ℂ)
    (hv : 1+v^2 ≠ 0) : (normalizedTickStopPolynomial f x v).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (2*f.q)
    (normalizedTickStopPolynomial_degree f x v)
  simp only [normalizedTickStopPolynomial,Polynomial.coeff_C_mul,
    (tickStopPolynomial_degree_top f x v).2,inv_mul_cancel₀ (pow_ne_zero _ hv)]

theorem normalizedTickStopPolynomial_coeff_continuousAt_zero (f : Flux) (x : ℝ) (n : ℕ) :
    ContinuousAt (fun v => (normalizedTickStopPolynomial f x v).coeff n) 0 := by
  simp only [normalizedTickStopPolynomial,Polynomial.coeff_C_mul]
  have hc : Continuous (fun v : ℂ => (1+v^2)^f.q) := by fun_prop
  exact (hc.continuousAt.inv₀ (by simp)).mul
    (tickStopPolynomial_coeff_continuous f x n).continuousAt

theorem tick_stop_roots_bounded (f : Flux) (x : ℝ) (v z : ℕ → ℂ)
    (hv : Tendsto v atTop (𝓝 0)) (hvn : ∀ n, v n ≠ 0) (hzn : ∀ n, z n ≠ 0)
    (hlevel : ∀ n, D f (v n)⁻¹ (z n) = (4*x:ℂ)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ‖z n‖ ≤ B := by
  have hden : ∀ᶠ n in atTop, 1+(v n)^2 ≠ 0 := by
    have hc : Continuous (fun v : ℂ => 1+v^2) := by fun_prop
    exact hv.eventually (hc.continuousAt.eventually_ne (by simp))
  obtain ⟨B,hB⟩ := monic_roots_eventually_bounded
    (fun n => normalizedTickStopPolynomial f x (v n)) (2*f.q)
    (fun i => (normalizedTickStopPolynomial f x 0).coeff i)
    (hden.mono fun n hn => normalizedTickStopPolynomial_monic f x (v n) hn)
    (Eventually.of_forall fun n => normalizedTickStopPolynomial_degree f x (v n))
    (fun i _ => (normalizedTickStopPolynomial_coeff_continuousAt_zero f x i).tendsto.comp hv)
  refine ⟨B,?_⟩
  filter_upwards [hB] with n hn
  apply hn (z n)
  simp only [Polynomial.IsRoot.def,normalizedTickStopPolynomial,Polynomial.eval_mul,
    Polynomial.eval_C,tickStopPolynomial_eval f x (v n) (z n) (hvn n) (hzn n),hlevel n,
    sub_self,mul_zero]

set_option maxHeartbeats 200000 in
theorem energy_stop_roots_bounded (f : Flux) (x : ℝ) (v z e : ℕ → ℂ) (v₀ z₀ : ℂ)
    (hv : Tendsto v atTop (𝓝 v₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (he : ∀ n, StopProofs.resolvedTrace f (v n,z n,e n) = (4*x:ℂ)) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ‖e n‖ ≤ B := by
  have hp : Tendsto (fun n => (v n,z n)) atTop (𝓝 (v₀,z₀)) := hv.prodMk_nhds hz
  have hc (i : ℕ) : Tendsto (fun n => (energyStopPolynomial f x (v n) (z n)).coeff i)
      atTop (𝓝 ((energyStopPolynomial f x v₀ z₀).coeff i)) := by
    have hci : Tendsto (fun p : ℂ × ℂ => (energyStopPolynomial f x p.1 p.2).coeff i)
        (𝓝 (v₀,z₀)) (𝓝 ((energyStopPolynomial f x v₀ z₀).coeff i)) :=
      (energyStopPolynomial_coeff_continuous f x i).continuousAt.tendsto
    have hcomp := hci.comp hp
    simpa only [Function.comp_def] using hcomp
  obtain ⟨B,hB⟩ := monic_roots_eventually_bounded
    (fun n => energyStopPolynomial f x (v n) (z n)) f.q
    (fun i => (energyStopPolynomial f x v₀ z₀).coeff i)
    (Eventually.of_forall fun n => (energyStopPolynomial_monic f x (v n) (z n)).1)
    (Eventually.of_forall fun n => (energyStopPolynomial_monic f x (v n) (z n)).2)
    (fun i _ => hc i)
  refine ⟨B,?_⟩
  filter_upwards [hB] with n hn
  apply hn (e n)
  simp only [Polynomial.IsRoot.def,energyStopPolynomial_eval,he n,sub_self]

theorem ordered_constant_pow (M : Mat₂ ℂ) (n : ℕ) : ordered (fun _ => M) n = M^n := by
  induction n with
  | zero => simp [ordered]
  | succ n ih => simp only [ordered,ih,pow_succ']

theorem tickStopPolynomial_zero_zero (f : Flux) (x : ℝ) :
    (tickStopPolynomial f x 0).eval 0 = 1 := by
  let Q : Mat₂ ℂ := !![1,0;0,0]
  have hrow (j : ℕ) : (tickStopRow f 0 j).map (Polynomial.evalRingHom 0) = Q := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [tickStopRow,Q]
  have he := polyOrdered_eval (tickStopRow f 0) f.q 0
  simp only [hrow,ordered_constant_pow] at he
  have hQ : IsIdempotentElem Q := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [Q,Matrix.mul_apply,Fin.sum_univ_two]
  rw [hQ.pow_eq f.q_pos.ne'] at he
  have ht := congrArg Matrix.trace he
  rw [← AddMonoidHom.map_trace (Polynomial.evalRingHom 0)] at ht
  simp only [Polynomial.coe_evalRingHom] at ht
  simp only [tickStopPolynomial,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,zero_pow f.q_pos.ne',
    mul_zero,sub_zero,ht]
  simp [Q,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]

theorem stopped_z_limit_nonzero (f : Flux) (x : ℝ) (v z : ℕ → ℂ) (z₀ : ℂ)
    (hv : Tendsto v atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 z₀))
    (hvn : ∀ n, v n ≠ 0) (hzn : ∀ n, z n ≠ 0)
    (hlevel : ∀ n, D f (v n)⁻¹ (z n) = (4*x:ℂ)) : z₀ ≠ 0 := by
  have heval := polynomial_eval_tendsto_of_coeff
    (fun n => tickStopPolynomial f x (v n)) (tickStopPolynomial f x 0) (2*f.q)
    (Eventually.of_forall fun n => (tickStopPolynomial_degree_top f x (v n)).1)
    (tickStopPolynomial_degree_top f x 0).1
    (fun i _ => (tickStopPolynomial_coeff_continuous f x i).continuousAt.tendsto.comp hv) z z₀ hz
  have heq : (fun n => (tickStopPolynomial f x (v n)).eval (z n)) = fun _ => (0:ℂ) := by
    funext n
    rw [tickStopPolynomial_eval f x (v n) (z n) (hvn n) (hzn n),hlevel n,sub_self,mul_zero]
  rw [heq] at heval
  have hh : (tickStopPolynomial f x 0).eval z₀ = 0 := tendsto_nhds_unique heval tendsto_const_nhds
  intro hz₀
  rw [hz₀,tickStopPolynomial_zero_zero] at hh
  exact one_ne_zero hh

theorem complex_level_root_real (f : Flux) (x : ℝ) (hx : |x| < 1) (E : ℂ)
    (hE : ((P f).map Complex.ofRealHom).eval E = (4*x:ℂ)) :
    ∃ e : ℝ, E = (e:ℂ) ∧ (P f).eval e = 4*x := by
  have hs := level_splits_of_chambers f (prop1_chambers f) x (abs_lt.mp hx)
  have hr : ((P f-C (4*x)).map Complex.ofRealHom).IsRoot E := by
    simpa only [Polynomial.IsRoot.def,Polynomial.map_sub,Polynomial.map_C,
      Polynomial.eval_sub,Polynomial.eval_C,Complex.ofRealHom_eq_coe,Complex.ofReal_mul,
      Complex.ofReal_ofNat,hE,sub_self]
  obtain ⟨e,he⟩ := hs.mem_range_of_isRoot (level_polynomial_ne_zero f x) hr
  have hE' : E = (e:ℂ) := he.symm
  refine ⟨e,hE',?_⟩
  apply Complex.ofReal_injective
  rw [hE'] at hE
  change ((P f).map Complex.ofRealHom).eval (Complex.ofRealHom e) = (4*x:ℂ) at hE
  rw [Polynomial.eval_map_apply] at hE
  simpa only [Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_ofNat] using hE

end HarperSquare.ProveFlow
