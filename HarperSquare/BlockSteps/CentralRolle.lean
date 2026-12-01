import HarperSquare.EnergyAnalysis
import HarperSquare.FoldProofs.Central
import Mathlib.Analysis.Calculus.DerivativeTest

/-! Lemma 2.2, Step 4: the Rolle-exhaustion and maximum proofs,
parameterised by centre simplicity so that Energy can use them without a cycle.
The ProveSite counterparts delegate to these proofs. -/
noncomputable section
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.BlockSteps

theorem chi_square (f : Flux) (hq : Even f.q) : chi f ^ 2 = 1 := by
  obtain ⟨m,hm⟩ := hq
  have hc : chi f = (-1:ℝ)^m := by
    unfold chi
    rw [hm]
    push_cast
    convert Real.cos_nat_mul_pi m using 1 <;> congr 1 <;> ring
  rw [hc, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem path_even_first (f : Flux) (heven : (P f).comp (-X) = P f) :
    (P f).derivative.eval 0 = 0 := by
  have hh := congrArg (fun p : ℝ[X] => p.derivative.eval 0) heven
  simp only [derivative_comp, derivative_neg, derivative_X, eval_mul,
    eval_comp, eval_neg, eval_X, neg_zero, eval_one, mul_neg_one] at hh
  linarith

/-- The adjacent roots enclosing zero have no other critical point.
The exhaustion and simplicity here are exactly the Rolle count in Step 3. -/
theorem central_gap (f : Flux) (heven : (P f).comp (-X) = P f)
    (hdeg : (P f).natDegree = f.q)
    (hs : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (P f).eval a = 0 ∧ (P f).eval b = 0 ∧
      (∀ y ∈ Ioo a b, (P f).derivative.eval y = 0 → y = 0) ∧
      (P f).derivative.derivative.eval 0 ≠ 0 := by
  obtain ⟨e,he,c,hgap,hr,hsimple,hdeg,hsplit⟩ :=
    rolle_count_of_roots f hdeg hs
  obtain ⟨i,hi⟩ := (hr 0).mp (path_even_first f heven)
  let l : Fin (f.q-1) → Fin f.q := fun j => ⟨j.val,by have := j.isLt; omega⟩
  let r : Fin (f.q-1) → Fin f.q := fun j => ⟨j.val+1,by have := j.isLt; omega⟩
  have h0 : e (l i) < 0 ∧ 0 < e (r i) := by simpa only [← hi] using hgap i
  refine ⟨e (l i),e (r i),h0.1,h0.2,he _,he _,?_,?_⟩
  · intro y hy hd
    obtain ⟨j,rfl⟩ := (hr y).mp hd
    have hij : j = i := by
      rcases lt_trichotomy j i with hji | hji | hij
      · have hle : r j ≤ l i := by change j.val+1 ≤ i.val; omega
        have hlt := (hgap j).2.trans_le (e.monotone hle)
        exact (not_lt_of_ge hy.1.le hlt).elim
      · exact hji
      · have hle : r i ≤ l j := by change i.val+1 ≤ j.val; omega
        have hlt := (e.monotone hle).trans_lt (hgap j).1
        exact (not_lt_of_ge hy.2.le hlt).elim
    simpa only [hij] using hi
  · simpa only [hi] using hsimple i

theorem polynomial_second_neg_at_max (p : ℝ[X]) (a : ℝ)
    (hmax : IsLocalMax p.eval a) (hd : p.derivative.eval a = 0)
    (hdd : p.derivative.derivative.eval a ≠ 0) :
    p.derivative.derivative.eval a < 0 := by
  have h1 : deriv p.eval = p.derivative.eval := funext (fun x => (p.hasDerivAt x).deriv)
  have h2 : deriv p.derivative.eval = p.derivative.derivative.eval :=
    funext (fun x => (p.derivative.hasDerivAt x).deriv)
  by_contra hn
  have hp : 0 < deriv (deriv p.eval) a := by
    rw [h1,h2]
    exact lt_of_le_of_ne (le_of_not_gt hn) hdd.symm
  have hmin := isLocalMin_of_deriv_deriv_pos hp (by rw [h1]; exact hd)
    p.continuous.continuousAt
  have heq : p.eval =ᶠ[𝓝 a] fun _ => p.eval a := by
    filter_upwards [hmax,hmin] with x hle hge
    exact le_antisymm hle hge
  have hh := heq.deriv.deriv_eq
  rw [h1,h2] at hh
  exact hdd (by simpa using hh)

theorem central_second_neg (f : Flux) (hq : Even f.q)
    (heven : (P f).comp (-X) = P f) (hdeg : (P f).natDegree = f.q)
    (hs : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0) :
    chi f*(P f).derivative.derivative.eval 0 < 0 := by
  obtain ⟨a,b,ha,hb,hPa,hPb,honly,hdd⟩ := central_gap f heven hdeg hs
  let Q : ℝ[X] := C (chi f) * P f
  have hQ0 : Q.eval 0 = 4 := by
    simp only [Q,eval_mul,eval_C,FoldProofs.central_value f hq]
    nlinarith [chi_square f hq]
  have hQa : Q.eval a = 0 := by simp [Q,hPa]
  have hQb : Q.eval b = 0 := by simp [Q,hPb]
  have hchi := FoldProofs.chi_nonzero_of_even f hq
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨0,ha.le,hb.le⟩) Q.continuous.continuousOn
  have hheight : 4 ≤ Q.eval y := by
    have hh : Q.eval 0 ≤ Q.eval y := hmax ⟨ha.le,hb.le⟩
    rwa [hQ0] at hh
  have hy' : y ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne hy.1 (by intro he; subst y; rw [hQa] at hheight; norm_num at hheight)
    · exact lt_of_le_of_ne hy.2 (by intro he; subst y; rw [hQb] at hheight; norm_num at hheight)
  have hym : IsLocalMax Q.eval y := hmax.isLocalMax
    (Icc_mem_nhds hy'.1 hy'.2)
  have hcritical : (P f).derivative.eval y = 0 := by
    have hz := hym.hasDerivAt_eq_zero (Q.hasDerivAt y)
    simpa only [Q,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,
      mul_eq_zero, hchi, false_or] using hz
  have hy0 := honly y hy' hcritical
  have hm0 : IsLocalMax Q.eval 0 := by simpa only [hy0] using hym
  have hdQ : Q.derivative.eval 0 = 0 := by
    simp [Q,path_even_first f heven]
  have hddQ : Q.derivative.derivative.eval 0 ≠ 0 := by
    simpa [Q] using mul_ne_zero hchi hdd
  simpa [Q] using polynomial_second_neg_at_max Q 0 hm0 hdQ hddQ


end HarperSquare.BlockSteps
