import HarperSquare.MeanSteps.PhaseFreeArea
import HarperSquare.MeanSteps.RationalForm
import HarperSquare.MeanSteps.ChartContinuation
import HarperSquare.MeanSteps.AxialFoundation
import HarperSquare.MeanSteps.PhaseProduct
import HarperSquare.Core
import HarperSquare.ProveWalk.MatrixPowers
import HarperSquare.ProveWalk.HalfStepArea
import HarperSquare.ProveWalk.FactoredRootArea
import HarperSquare.ProveWalk.AnalyticRoots
import HarperSquare.ProveWalk.PolynomialCharts
import HarperSquare.ProveWalk.AxialModel
import HarperSquare.ProveWalk.AreaContinuation
import HarperSquare.ProveWalk.AreaPullback
import HarperSquare.ProveWalk.AxialTraceProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
Statement layer for the preprint, §6 (axial nodes and area).
The axial product here is a different object from the diagonal product `transfer`.
Proof comments identify the steps of the printed argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare
namespace Preprint

attribute [local fun_prop] analyticAt_fst analyticAt_snd


/-- Nonzero constant terms of the universal recurrence. Specialization at
(1,1) reduces this to the already proved literal constant-term induction. -/
lemma axialModel_constant_ne_zero (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1) (forward : Bool) :
    (if forward then (ProveWalk.axialModelPair phases n).2
      else (ProveWalk.axialModelPair phases n).1).coeff 0 ≠ 0 := by
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := axial_degrees phases n hn hp h0
  have hunit : (1:ℂ) ≠ 0 ∧ (1:ℂ) ≠ 0 := by norm_num
  have hs := axialModelPair_specializes phases n (1,1) hunit
  have hmap : (if forward then (ProveWalk.axialModelPair phases n).2
      else (ProveWalk.axialModelPair phases n).1).map (ProveWalk.axialParameterEval (1,1) hunit) =
      (if forward then (clearedAxial phases 1 1 n).2 else (clearedAxial phases 1 1 n).1) := by
    cases forward
    · exact hs.1
    · exact hs.2
  have hc : (if forward then (clearedAxial phases 1 1 n).2
      else (clearedAxial phases 1 1 n).1).eval 0 ≠ 0 := by
    have hh := hd 1 1 hunit.1 hunit.2
    cases forward
    · change (clearedAxial phases 1 1 n).1.eval 0 ≠ 0
      rw [hh.2.2.2.2.2.1,one_mul]
      exact hcz
    · change (clearedAxial phases 1 1 n).2.eval 0 ≠ 0
      rw [hh.2.2.2.2.1]
      exact hcz
  intro hz
  apply hc
  rw [← hmap,← coeff_zero_eq_eval_zero,coeff_map,hz,map_zero]

/-- A dense simultaneous chart locus for all intermediate cleared pairs.
Irreducible factors are treated separately and multiplicities retained,
as in Proposition 6.2, Steps 1--3 and the continuation paragraph. -/
lemma clearedAxial_simultaneous_charts (phases : ℕ → ℂ) (N : ℕ)
    (hp : ∀ j, j < N → phases j ≠ 0) (h0 : phases 0 = 1) :
    ∃ U : Set Pair, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
      (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ forward : Bool,
        ∃ η : Fin (if forward then 2*k-2 else 2*k-1) → Pair → ℂ,
          (∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0) ∧
          (∀ᶠ s in 𝓝 p, (if forward then (clearedAxial phases s.1 s.2 k).2
              else (clearedAxial phases s.1 s.2 k).1) =
            C (if forward then (clearedAxial phases s.1 s.2 k).2
              else (clearedAxial phases s.1 s.2 k).1).leadingCoeff*∏ j, (X-C (η j s))) := by
  classical
  let P : Fin N × Bool → Polynomial ProveWalk.AxialParameters := fun i =>
    if i.2 then (ProveWalk.axialModelPair phases (i.1.val+1)).2
      else (ProveWalk.axialModelPair phases (i.1.val+1)).1
  have hConst : ∀ i, (P i).coeff 0 ≠ 0 := by
    intro i
    exact axialModel_constant_ne_zero phases (i.1.val+1) (by omega)
      (fun j hj => hp j (by omega)) h0 i.2
  obtain ⟨U,hUo,hUd,hUc⟩ := ProveWalk.axial_polynomials_generic_charts P hConst
  refine ⟨U,hUo,hUd,?_⟩
  intro p hpU
  have hu := (hUc p hpU).1
  refine ⟨hu,?_⟩
  intro k hk hkN forward
  let i : Fin N × Bool := (⟨k-1,by omega⟩,forward)
  have hPi : P i = if forward then (ProveWalk.axialModelPair phases k).2
      else (ProveWalk.axialModelPair phases k).1 := by
    dsimp only [P,i]
    rw [show k-1+1 = k by omega]
  have hcharts := (hUc p hpU).2 i
  let Q : Pair → Polynomial ℂ := fun s => if forward then (clearedAxial phases s.1 s.2 k).2
    else (clearedAxial phases s.1 s.2 k).1
  have heq : ProveWalk.axialPolynomialFamily (P i) =ᶠ[𝓝 p] Q := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hu.1,
      continuous_snd.continuousAt.eventually_ne hu.2] with s hs1 hs2
    rw [ProveWalk.axialPolynomialFamily_of_unit _ s ⟨hs1,hs2⟩,hPi]
    have hs := axialModelPair_specializes phases k s ⟨hs1,hs2⟩
    cases forward
    · exact hs.1
    · exact hs.2
  have hQc := hcharts.congr heq
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := axial_degrees phases k hk
    (fun j hj => hp j (by omega)) h0
  have hh := hd p.1 p.2 hu.1 hu.2
  have hdeg : (Q p).natDegree = if forward then 2*k-2 else 2*k-1 := by
    cases forward
    · exact hh.1
    · exact hh.2.1
  have hQ0 : Q p ≠ 0 := by
    intro hz
    have hc : (Q p).eval 0 ≠ 0 := by
      cases forward
      · change (clearedAxial phases p.1 p.2 k).1.eval 0 ≠ 0
        rw [hh.2.2.2.2.2.1]
        exact mul_ne_zero hu.1 hcz
      · change (clearedAxial phases p.1 p.2 k).2.eval 0 ≠ 0
        rw [hh.2.2.2.2.1]
        exact hcz
    exact hc (by rw [hz,eval_zero])
  exact hQc.of_natDegree _ hdeg hQ0

/-- The square-free fibre case of the analytic charts used in 6.2. The
degree and the nonzero constant term are supplied by the axial induction. -/
lemma clearedAxial_charts_of_separable (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0) (forward : Bool)
    (hsep : (if forward then (clearedAxial phases p.1 p.2 n).2
      else (clearedAxial phases p.1 p.2 n).1).Separable) :
    ∃ η : Fin (if forward then 2*n-2 else 2*n-1) → Pair → ℂ,
      (∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0) ∧
      (∀ᶠ s in 𝓝 p, (if forward then (clearedAxial phases s.1 s.2 n).2
          else (clearedAxial phases s.1 s.2 n).1) =
        C (if forward then (clearedAxial phases s.1 s.2 n).2
          else (clearedAxial phases s.1 s.2 n).1).leadingCoeff*∏ j, (X-C (η j s))) := by
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases n hn hp h0
  let P : Pair → Polynomial ℂ := fun s => if forward then (clearedAxial phases s.1 s.2 n).2
    else (clearedAxial phases s.1 s.2 n).1
  have hconst : (P p).eval 0 ≠ 0 := by
    have hh := hd p.1 p.2 hp₀.1 hp₀.2
    cases forward
    · change (clearedAxial phases p.1 p.2 n).1.eval 0 ≠ 0
      rw [hh.2.2.2.2.2.1]
      exact mul_ne_zero hp₀.1 hcz
    · change (clearedAxial phases p.1 p.2 n).2.eval 0 ≠ 0
      rw [hh.2.2.2.2.1]
      exact hcz
  have hA : ∀ z : ℂ, AnalyticAt ℂ (fun v : Pair × ℂ => (P v.1).eval v.2) (p,z) := by
    intro z
    have ha : AnalyticAt ℂ (fun s : Pair × ℂ => s.1.1) (p,z) := by fun_prop
    have hb : AnalyticAt ℂ (fun s : Pair × ℂ => s.1.2) (p,z) := by fun_prop
    have he : AnalyticAt ℂ (fun s : Pair × ℂ => s.2) (p,z) := analyticAt_snd
    have h := clearedAxial_analytic_eval_comp phases n (p,z)
      (fun s : Pair × ℂ => s.1.1) (fun s => s.1.2) (fun s => s.2)
      ha hb he hp₀.1 hp₀.2
    cases forward
    · exact h.1
    · exact h.2
  have hdegree : ∀ᶠ s in 𝓝 p, (P s).natDegree = if forward then 2*n-2 else 2*n-1 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
      continuous_snd.continuousAt.eventually_ne hp₀.2] with s hs₁ hs₂
    have hh := hd s.1 s.2 hs₁ hs₂
    cases forward
    · exact hh.1
    · exact hh.2.1
  exact ProveWalk.analytic_charts_of_separable _ P p hsep hconst hA hdegree

/-- Proposition 6.2, Step 1: the cleared pair has no common zero.
At a nonzero parameter this is invertibility of the two triangular updates;
at zero it is the nonzero constant term already tracked by the induction. -/
lemma clearedAxial_no_common_zero (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (η : ℂ)
    (hP : (clearedAxial phases a b n).1.eval η = 0) :
    (clearedAxial phases a b n).2.eval η ≠ 0 := by
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases n hn hp h0
  have hh := hd a b ha hb
  by_cases hη : η = 0
  · subst η
    rw [hh.2.2.2.2.1]
    exact hcz
  · intro hQ
    obtain ⟨hm, hq⟩ := hh.2.2.2.2.2.2 η hη
    have h01 : (axialProduct phases n a b η) 0 1 = 0 := by
      exact (mul_eq_zero.mp (hm.symm.trans hP)).resolve_left
        (div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hη)) hb)
    have h11 : (axialProduct phases n a b η) 1 1 = 0 := by
      exact (mul_eq_zero.mp (hq.symm.trans hQ)).resolve_left
        (div_ne_zero (pow_ne_zero _ hη) hb)
    have hdet := axialProduct_det phases n a b η hb
    simp [Matrix.det_fin_two, h01, h11] at hdet

/-- Proposition 6.2, Step 1: the intermediate pair also has no common zero;
on a backward zero the first half-step multiplies the forward value by b*eta. -/
lemma clearedAxial_halfstep_no_common_zero (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n+1 → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (η : ℂ)
    (hP : (clearedAxial phases a b (n+1)).1.eval η = 0) :
    (clearedAxial phases a b (n+2)).2.eval η ≠ 0 := by
  have hQ := clearedAxial_no_common_zero phases (n+1) (by omega) hp h0 a b ha hb η hP
  have hη : η ≠ 0 := by
    intro hη
    subst η
    obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases (n+1) (by omega) hp h0
    have hZ := (hd a b ha hb).2.2.2.2.2.1
    rw [hP] at hZ
    exact (mul_ne_zero ha hcz) hZ.symm
  have hstep : (clearedAxial phases a b (n+2)).2.eval η =
      b*η*(clearedAxial phases a b (n+1)).2.eval η := by
    change (C b*X*(clearedAxial phases a b (n+1)).2+
      (X-C ((phases (n+1))⁻¹/a))*(clearedAxial phases a b (n+1)).1).eval η = _
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, hP, mul_zero, add_zero]
  rw [hstep]
  exact mul_ne_zero (mul_ne_zero hb hη) hQ

/-- Coefficient of du ∧ dz in d log a ∧ d log b; genuine complex derivatives. -/
def logArea (a b : Pair → ℂ) (p : Pair) : ℂ :=
  (fderiv ℂ a p (1,0)*fderiv ℂ b p (0,1) -
    fderiv ℂ a p (0,1)*fderiv ℂ b p (1,0))/(a p*b p)

/-- Proposition 6.2, Step 1: the backward root product is a constant
multiple of xi_plus, so its summed logarithmic differential is d log xi_plus. -/
lemma axial_backward_vieta_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 =
        C (clearedAxial phases s.1 s.2 n).1.leadingCoeff * ∏ j, (X-C (η j s)))
    (b : Pair → ℂ) (hb : b p ≠ 0) :
    (∑ j, logArea (η j) b p) = logArea Prod.fst b p := by
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases n hn hp h0
  have hunit : ∀ᶠ s : Pair in 𝓝 p, s.1 ≠ 0 ∧ s.2 ≠ 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
      continuous_snd.continuousAt.eventually_ne hp₀.2] with s hs₁ hs₂
    exact ⟨hs₁, hs₂⟩
  have hP : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 = C cm*∏ j, (X-C (η j s)) := by
    filter_upwards [hroots, hunit] with s hs hu
    rw [(hd s.1 s.2 hu.1 hu.2).2.2.1] at hs
    exact hs
  have hZ : ∀ᶠ s in 𝓝 p, (clearedAxial phases s.1 s.2 n).1.eval 0 = s.1*cz := by
    filter_upwards [hunit] with s hu
    exact (hd s.1 s.2 hu.1 hu.2).2.2.2.2.2.1
  exact ProveWalk.local_vieta_area (2*n-1)
    (fun s => (clearedAxial phases s.1 s.2 n).1) Prod.fst b η p cm cz hcm hcz
    (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).differentiableAt hp₀.1 hb
    (fun j => ⟨(ha j).1.differentiableAt, (ha j).2⟩) hP hZ

/-- Proposition 6.2, Step 1: the forward root product is constant, so its
summed logarithmic differential gives zero in the second half-step. -/
lemma axial_forward_vieta_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-2) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).2 =
        C (clearedAxial phases s.1 s.2 n).2.leadingCoeff * ∏ j, (X-C (η j s)))
    (b : Pair → ℂ) (hb : b p ≠ 0) :
    (∑ j, logArea (η j) b p) = 0 := by
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases n hn hp h0
  have hunit : ∀ᶠ s : Pair in 𝓝 p, s.1 ≠ 0 ∧ s.2 ≠ 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
      continuous_snd.continuousAt.eventually_ne hp₀.2] with s hs₁ hs₂
    exact ⟨hs₁, hs₂⟩
  have hP : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).2 = C cp*∏ j, (X-C (η j s)) := by
    filter_upwards [hroots, hunit] with s hs hu
    rw [(hd s.1 s.2 hu.1 hu.2).2.2.2.1] at hs
    exact hs
  have hZ : ∀ᶠ s in 𝓝 p, (clearedAxial phases s.1 s.2 n).2.eval 0 = (1:ℂ)*cz := by
    filter_upwards [hunit] with s hu
    simpa only [one_mul] using (hd s.1 s.2 hu.1 hu.2).2.2.2.2.1
  have hv := ProveWalk.local_vieta_area (2*n-2)
    (fun s => (clearedAxial phases s.1 s.2 n).2) (fun _ => 1) b η p cp cz hcp hcz
    (hasFDerivAt_const (1:ℂ) p).differentiableAt (by norm_num) hb
    (fun j => ⟨(ha j).1.differentiableAt, (ha j).2⟩) hP hZ
  exact hv.trans (ProveWalk.areaCoefficient_const_left b 1 p)

/-- Proposition 6.2, Step 3: on the backward roots the first half-step
adds exactly one unit, by its b*eta multiplier and the backward Vieta sum. -/
lemma axial_first_halfstep_area (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n+1 → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*(n+1)-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 (n+1)).1 =
        C (clearedAxial phases s.1 s.2 (n+1)).1.leadingCoeff * ∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+2)).2.eval (η j s)) p)-
      (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+1)).2.eval (η j s)) p) =
        logArea Prod.fst Prod.snd p := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j, logArea (η j) Prod.snd p := by
      apply Finset.sum_congr rfl
      intro j _
      have hroot := local_factor_root _
        (fun s => (clearedAxial phases s.1 s.2 (n+1)).1) p η hroots j
      have hrel : (fun s => (clearedAxial phases s.1 s.2 (n+2)).2.eval (η j s))
          =ᶠ[𝓝 p] (fun s => s.2*η j s*(clearedAxial phases s.1 s.2 (n+1)).2.eval (η j s)) := by
        filter_upwards [hroot] with s hs
        change (C s.2*X*(clearedAxial phases s.1 s.2 (n+1)).2+
          (X-C ((phases (n+1))⁻¹/s.1))*(clearedAxial phases s.1 s.2 (n+1)).1).eval (η j s) = _
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, hs, mul_zero, add_zero]
      rw [show logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+2)).2.eval (η j s)) p =
          logArea (η j) (fun s => s.2*η j s*(clearedAxial phases s.1 s.2 (n+1)).2.eval (η j s)) p from
        ProveWalk.areaCoefficient_congr _ _ _ _ p Filter.EventuallyEq.rfl hrel]
      exact ProveWalk.first_halfstep_area (η j) Prod.snd
        (fun s => (clearedAxial phases s.1 s.2 (n+1)).2.eval (η j s)) p
        (ha j).1.differentiableAt (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).differentiableAt
        (clearedAxial_analytic_eval phases (n+1) p hp₀ (η j) (ha j).1).2.differentiableAt
        (ha j).2 hp₀.2
        (clearedAxial_no_common_zero phases (n+1) (by omega) hp h0
          p.1 p.2 hp₀.1 hp₀.2 (η j p) hroot.eq_of_nhds)
    _ = _ := axial_backward_vieta_area phases (n+1) (by omega) hp h0 p hp₀ η ha hroots
      Prod.snd hp₀.2

/-- Proposition 6.2, Step 3: on the updated forward roots the second
half-step adds zero, since that root product is constant. -/
lemma axial_second_halfstep_area (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n+2 → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*(n+2)-2) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 (n+2)).2 =
        C (clearedAxial phases s.1 s.2 (n+2)).2.leadingCoeff * ∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+2)).1.eval (η j s)) p)-
      (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+1)).1.eval (η j s)) p) = 0 := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hsum : (∑ j, logArea (η j) Prod.snd p) = 0 :=
    axial_forward_vieta_area phases (n+2) (by omega) hp h0 p hp₀ η ha hroots Prod.snd hp₀.2
  calc
    _ = ∑ j, -logArea (η j) Prod.snd p := by
      apply Finset.sum_congr rfl
      intro j _
      have hroot := local_factor_root _
        (fun s => (clearedAxial phases s.1 s.2 (n+2)).2) p η hroots j
      have hrel : (fun s => (clearedAxial phases s.1 s.2 (n+2)).1.eval (η j s))
          =ᶠ[𝓝 p] (fun s => η j s/s.2*(clearedAxial phases s.1 s.2 (n+1)).1.eval (η j s)) := by
        filter_upwards [hroot] with s hs
        change (C s.2⁻¹*X*(clearedAxial phases s.1 s.2 (n+1)).1+
          (C s.1-C (phases (n+1))*X)*(clearedAxial phases s.1 s.2 (n+2)).2).eval (η j s) = _
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, hs, mul_zero, add_zero,
          div_eq_mul_inv]
        ring
      rw [show logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+2)).1.eval (η j s)) p =
          logArea (η j) (fun s => η j s/s.2*(clearedAxial phases s.1 s.2 (n+1)).1.eval (η j s)) p from
        ProveWalk.areaCoefficient_congr _ _ _ _ p Filter.EventuallyEq.rfl hrel]
      apply ProveWalk.second_halfstep_area (η j) Prod.snd
        (fun s => (clearedAxial phases s.1 s.2 (n+1)).1.eval (η j s)) p
        (ha j).1.differentiableAt (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).differentiableAt
        (clearedAxial_analytic_eval phases (n+1) p hp₀ (η j) (ha j).1).1.differentiableAt
        (ha j).2 hp₀.2
      intro hP
      exact (clearedAxial_halfstep_no_common_zero phases n
        (fun j hj => hp j (by omega)) h0 p.1 p.2 hp₀.1 hp₀.2 (η j p) hP) hroot.eq_of_nhds
    _ = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]

/-- Proposition 6.2, Step 2, specialized to two cleared axial polynomials.
The no-common-root premise is discharged by either of the preceding
invertibility lemmas in the two uses of this exchange in Step 3. -/
lemma axial_root_area_exchange (phases : ℕ → ℂ) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hp : ∀ j, j < max n k → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-1) → Pair → ℂ) (ζ : Fin (2*k-2) → Pair → ℂ)
    (hη : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hζ : ∀ j, AnalyticAt ℂ (ζ j) p ∧ ζ j p ≠ 0)
    (hP : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 =
        C (clearedAxial phases s.1 s.2 n).1.leadingCoeff*∏ j, (X-C (η j s)))
    (hQ : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 k).2 =
        C (clearedAxial phases s.1 s.2 k).2.leadingCoeff*∏ j, (X-C (ζ j s)))
    (hNoCommon : ∀ t : ℂ, (clearedAxial phases p.1 p.2 n).1.eval t = 0 →
      (clearedAxial phases p.1 p.2 k).2.eval t ≠ 0) :
    (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 k).2.eval (η j s)) p) =
      ∑ j, logArea (ζ j) (fun s => (clearedAxial phases s.1 s.2 n).1.eval (ζ j s)) p := by
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ :=
    axial_degrees phases n hn (fun j hj => hp j (lt_of_lt_of_le hj (Nat.le_max_left _ _))) h0
  obtain ⟨dm, dp, dz, hdm, hdp, hdz, he⟩ :=
    axial_degrees phases k hk (fun j hj => hp j (lt_of_lt_of_le hj (Nat.le_max_right _ _))) h0
  have hunit : ∀ᶠ s : Pair in 𝓝 p, s.1 ≠ 0 ∧ s.2 ≠ 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
      continuous_snd.continuousAt.eventually_ne hp₀.2] with s hs₁ hs₂
    exact ⟨hs₁, hs₂⟩
  have hPf : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 = C cm*∏ j, (X-C (η j s)) := by
    filter_upwards [hP, hunit] with s hs hu
    rw [(hd s.1 s.2 hu.1 hu.2).2.2.1] at hs
    exact hs
  have hQc : ∀ᶠ s in 𝓝 p, (clearedAxial phases s.1 s.2 k).2.eval 0 = dz := by
    filter_upwards [hunit] with s hu
    exact (he s.1 s.2 hu.1 hu.2).2.2.2.2.1
  have hcross : ∀ i j, ζ j p-η i p ≠ 0 := by
    intro i j hij
    have hηroot := (local_factor_root _
      (fun s => (clearedAxial phases s.1 s.2 n).1) p η hP i).eq_of_nhds
    have hζroot := (local_factor_root _
      (fun s => (clearedAxial phases s.1 s.2 k).2) p ζ hQ j).eq_of_nhds
    rw [sub_eq_zero.mp hij] at hζroot
    exact hNoCommon (η i p) hηroot hζroot
  exact ProveWalk.factored_root_area_exchange (2*n-1) (2*k-2)
    (fun s => (clearedAxial phases s.1 s.2 n).1)
    (fun s => (clearedAxial phases s.1 s.2 k).2) η ζ p cm dz hcm hdz
    (fun j => ⟨(hη j).1.differentiableAt, (hη j).2⟩)
    (fun j => ⟨(hζ j).1.differentiableAt, (hζ j).2⟩) hcross hPf hQ hQc

/-- Proposition 6.2, Step 3: the two exchanges and the two half-step
increments give the printed induction whenever the three root lists are
locally analytic. The generic-chart/continuation step is separate. -/
lemma axial_area_induction_step (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n+2 → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*(n+1)-1) → Pair → ℂ)
    (η' : Fin (2*(n+2)-1) → Pair → ℂ)
    (ζ : Fin (2*(n+2)-2) → Pair → ℂ)
    (hη : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hη' : ∀ j, AnalyticAt ℂ (η' j) p ∧ η' j p ≠ 0)
    (hζ : ∀ j, AnalyticAt ℂ (ζ j) p ∧ ζ j p ≠ 0)
    (hP : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 (n+1)).1 =
        C (clearedAxial phases s.1 s.2 (n+1)).1.leadingCoeff*∏ j, (X-C (η j s)))
    (hP' : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 (n+2)).1 =
        C (clearedAxial phases s.1 s.2 (n+2)).1.leadingCoeff*∏ j, (X-C (η' j s)))
    (hQ : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 (n+2)).2 =
        C (clearedAxial phases s.1 s.2 (n+2)).2.leadingCoeff*∏ j, (X-C (ζ j s))) :
    (∑ j, logArea (η' j) (fun s => (clearedAxial phases s.1 s.2 (n+2)).2.eval (η' j s)) p)-
      (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 (n+1)).2.eval (η j s)) p) =
        logArea Prod.fst Prod.snd p := by
  have hfirst := axial_first_halfstep_area phases n (fun j hj => hp j (by omega)) h0 p hp₀ η hη hP
  have hsecond := axial_second_halfstep_area phases n hp h0 p hp₀ ζ hζ hQ
  have hOld := axial_root_area_exchange phases (n+1) (n+2) (by omega) (by omega)
    (fun j hj => hp j (by omega)) h0 p hp₀ η ζ hη hζ hP hQ
    (clearedAxial_halfstep_no_common_zero phases n (fun j hj => hp j (by omega)) h0
      p.1 p.2 hp₀.1 hp₀.2)
  have hNew := axial_root_area_exchange phases (n+2) (n+2) (by omega) (by omega)
    (fun j hj => hp j (by omega)) h0 p hp₀ η' ζ hη' hζ hP' hQ
    (clearedAxial_no_common_zero phases (n+2) (by omega) hp h0 p.1 p.2 hp₀.1 hp₀.2)
  linear_combination hfirst+hsecond-hOld+hNew

/-- Proposition 6.2, Step 3, last paragraph: restoring the surviving east
wrap from its cleared polynomial adds the last unit of logarithmic area. -/
lemma axial_restore_wrap_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 =
        C (clearedAxial phases s.1 s.2 n).1.leadingCoeff*∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j) (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p) =
      (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 n).2.eval (η j s)) p)+
        logArea Prod.fst Prod.snd p := by
  classical
  obtain ⟨cm, cp, cz, hcm, hcp, hcz, hd⟩ := axial_degrees phases n hn hp h0
  have hsum : (∑ j, (logArea (η j)
      (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p-
      logArea (η j) (fun s => (clearedAxial phases s.1 s.2 n).2.eval (η j s)) p)) =
        ∑ j, logArea (η j) Prod.snd p := by
    apply Finset.sum_congr rfl
    intro j _
    have hroot := local_factor_root _
      (fun s => (clearedAxial phases s.1 s.2 n).1) p η hroots j
    have hrel : (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) =ᶠ[𝓝 p]
        (fun s => s.2*(clearedAxial phases s.1 s.2 n).2.eval (η j s)/(η j s)^(n-1)) := by
      filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
        continuous_snd.continuousAt.eventually_ne hp₀.2,
        (ha j).1.continuousAt.eventually_ne (ha j).2] with s hs₁ hs₂ hsη
      have hq := ((hd s.1 s.2 hs₁ hs₂).2.2.2.2.2.2 (η j s) hsη).2
      rw [hq]
      field_simp [hs₂, hsη]
    rw [show logArea (η j) (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p =
        logArea (η j) (fun s => s.2*(clearedAxial phases s.1 s.2 n).2.eval (η j s)/(η j s)^(n-1)) p from
      ProveWalk.areaCoefficient_congr _ _ _ _ p Filter.EventuallyEq.rfl hrel]
    exact ProveWalk.restore_wrap_area (η j) Prod.snd
      (fun s => (clearedAxial phases s.1 s.2 n).2.eval (η j s)) p (n-1)
      (ha j).1.differentiableAt (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).differentiableAt
      (clearedAxial_analytic_eval phases n p hp₀ (η j) (ha j).1).2.differentiableAt
      (ha j).2 hp₀.2
      (clearedAxial_no_common_zero phases n hn hp h0 p.1 p.2 hp₀.1 hp₀.2
        (η j p) hroot.eq_of_nhds)
  rw [Finset.sum_sub_distrib,
    axial_backward_vieta_area phases n hn hp h0 p hp₀ η ha hroots Prod.snd hp₀.2] at hsum
  linear_combination hsum

/-- The simultaneous intermediate charts used in Proposition 6.2, Step 3. -/
def AxialChartsThrough (phases : ℕ → ℂ) (N : ℕ) (p : Pair) : Prop :=
  ∀ k, 1 ≤ k → k ≤ N → ∀ forward : Bool,
    ∃ η : Fin (if forward then 2*k-2 else 2*k-1) → Pair → ℂ,
      (∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0) ∧
      (∀ᶠ s in 𝓝 p, (if forward then (clearedAxial phases s.1 s.2 k).2
          else (clearedAxial phases s.1 s.2 k).1) =
        C (if forward then (clearedAxial phases s.1 s.2 k).2
          else (clearedAxial phases s.1 s.2 k).1).leadingCoeff*∏ j, (X-C (η j s)))

/-- Proposition 6.2, Step 3: one unit per additional cleared step. -/
lemma axial_cleared_area_count (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0) (hc : AxialChartsThrough phases n p)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hr : ∀ᶠ s in 𝓝 p, (clearedAxial phases s.1 s.2 n).1 =
      C (clearedAxial phases s.1 s.2 n).1.leadingCoeff*∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j) (fun s => (clearedAxial phases s.1 s.2 n).2.eval (η j s)) p) =
      ((n-1 : ℕ):ℂ)*logArea Prod.fst Prod.snd p := by
  classical
  revert hn hp hc η ha hr
  induction n using Nat.twoStepInduction with
  | zero => intro hn; omega
  | one =>
    intro hn hp hc η ha hr
    simp only [clearedAxial, eval_one, Nat.sub_self, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    exact ProveWalk.areaCoefficient_const_right (η j) 1 p
  | more m ih₀ ih₁ =>
    intro hn hp hc η ha hr
    obtain ⟨η₀,hη₀,hr₀⟩ := hc (m+1) (by omega) (by omega) false
    obtain ⟨ζ,hζ,hrζ⟩ := hc (m+2) (by omega) (by omega) true
    have hh := ih₁ (by omega) (fun j hj => hp j (by omega))
      (fun k hk hkN => hc k hk (by omega)) η₀ hη₀ hr₀
    have hs := axial_area_induction_step phases m hp h0 p hp₀ η₀ η ζ hη₀ ha hζ hr₀ hr hrζ
    rw [hh] at hs
    simp only [show m+1-1 = m by omega] at hs
    simp only [show m+1-1 = m by omega,show m+2-1 = m+1 by omega,
      Nat.cast_add,Nat.cast_one]
    linear_combination hs

/-- The coordinate coefficient of the axial logarithmic area form. -/
lemma logArea_coordinates (p : Pair) : logArea Prod.fst Prod.snd p = 1/(p.1*p.2) := by
  unfold logArea
  rw [(hasFDerivAt_fst (𝕜 := ℂ) (p := p)).fderiv,
    (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).fderiv]
  simp [ContinuousLinearMap.fst,ContinuousLinearMap.snd]

/-- Proposition 6.2, Step 3: restore the surviving wrap after induction. -/
lemma axial_area_from_intermediate_charts (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0) (hc : AxialChartsThrough phases n p)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hr : ∀ᶠ s in 𝓝 p, (clearedAxial phases s.1 s.2 n).1 =
      C (clearedAxial phases s.1 s.2 n).1.leadingCoeff*∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j) (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p) =
      n/(p.1*p.2) := by
  rw [axial_restore_wrap_area phases n hn hp h0 p hp₀ η ha hr,
    axial_cleared_area_count phases n hn hp h0 p hp₀ hc η ha hr,logArea_coordinates]
  have hn' : ((n-1 : ℕ):ℂ)+1 = (n:ℂ) := by
    exact_mod_cast (show n-1+1 = n by omega)
  linear_combination hn'/(p.1*p.2)

/-- Regularity of the surviving wrap on a supplied node chart, for the
continuation paragraph of Proposition 6.2. -/
lemma axial_gain_chart_regular (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0) (η : Pair → ℂ)
    (ha : AnalyticAt ℂ η p) (ha0 : η p ≠ 0)
    (hr : (clearedAxial phases p.1 p.2 n).1.eval (η p) = 0) :
    AnalyticAt ℂ (fun s => (axialProduct phases n s.1 s.2 (η s)) 1 1) p ∧
      (axialProduct phases n p.1 p.2 (η p)) 1 1 ≠ 0 := by
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := axial_degrees phases n hn hp h0
  have hrel : (fun s => (axialProduct phases n s.1 s.2 (η s)) 1 1) =ᶠ[𝓝 p]
      (fun s => s.2*(clearedAxial phases s.1 s.2 n).2.eval (η s)/(η s)^(n-1)) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp₀.1,
      continuous_snd.continuousAt.eventually_ne hp₀.2,
      ha.continuousAt.eventually_ne ha0] with s hs1 hs2 hsη
    rw [((hd s.1 s.2 hs1 hs2).2.2.2.2.2.2 (η s) hsη).2]
    field_simp [hs2,hsη]
  have hQa := (clearedAxial_analytic_eval phases n p hp₀ η ha).2
  refine ⟨((analyticAt_snd.mul hQa).div (ha.pow (n-1))
    (pow_ne_zero _ ha0)).congr hrel.symm,?_⟩
  intro hz
  have hQ0 := clearedAxial_no_common_zero phases n hn hp h0 p.1 p.2 hp₀.1 hp₀.2 (η p) hr
  apply hQ0
  rw [((hd p.1 p.2 hp₀.1 hp₀.2).2.2.2.2.2.2 (η p) ha0).2,hz,mul_zero]

/-- Proposition 6.2 and Remark 6.3 in the normalized parameter whose first phase is 1.
The unrestricted rescaling is proved in `arbitrary_first_phase_area` below. -/
theorem arbitrary_phase_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial phases s.1 s.2 n).1 =
        C (clearedAxial phases s.1 s.2 n).1.leadingCoeff * ∏ j, (X-C (η j s))) :
    (∑ j, logArea (η j)
      (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p) =
      n/(p.1*p.2) := by
  -- Proposition 6.2, Step 3: the algebraic Vieta/half-step count is
  -- symmetric in the complete root multiset. Implicit differentiation
  -- and splitting-field descent give a rational identity; evaluate it
  -- on these supplied analytic charts, including repeated roots.
  classical
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := axial_degrees phases n hn hp h0
  let G : Fin (2*n-1) → Pair → ℂ :=
    fun j s => (axialProduct phases n s.1 s.2 (η j s)) 1 1
  have hG (j : Fin (2*n-1)) : AnalyticAt ℂ (G j) p ∧ G j p ≠ 0 := by
    exact axial_gain_chart_regular phases n hn hp h0 p hp₀ (η j) (ha j).1 (ha j).2
      (local_factor_root _ (fun s => (clearedAxial phases s.1 s.2 n).1) p η hroots j).eq_of_nhds
  have hunit : ∀ᶠ s : Pair in 𝓝 p, s.1 ≠ 0 ∧ s.2 ≠ 0 :=
    (continuous_fst.continuousAt.eventually_ne hp₀.1).and
      (continuous_snd.continuousAt.eventually_ne hp₀.2)
  have hr : ∀ᶠ s in 𝓝 p,
      ((ProveWalk.axialModelPair phases n).1.map MeanSteps.globalParameterEval).map
        (Pi.evalRingHom (fun _ : Pair => ℂ) s) = C cm*∏ j, (X-C (η j s)) := by
    filter_upwards [hunit,hroots] with s hs hsroot
    rw [Polynomial.map_map,MeanSteps.globalParameterEval_unit_hom s hs,
      (axialModelPair_specializes phases n s hs).1]
    rwa [(hd s.1 s.2 hs.1 hs.2).2.2.1] at hsroot
  have hg (j : Fin (2*n-1)) : G j =ᶠ[𝓝 p] (fun s =>
      s.2*MeanSteps.globalPolynomialValue (ProveWalk.axialModelPair phases n).2 (η j) s/
        (η j s)^(n-1)) := by
    filter_upwards [hunit,(ha j).1.continuousAt.eventually_ne (ha j).2] with s hs hsη
    rw [MeanSteps.globalPolynomialValue_unit _ _ s hs,
      (axialModelPair_specializes phases n s hs).2,
      ((hd s.1 s.2 hs.1 hs.2).2.2.2.2.2.2 (η j s) hsη).2]
    dsimp only [G]
    field_simp [hs.2,hsη]
  have hcount := MeanSteps.chart_area_from_rational phases n hn hp h0 p hp₀ η G ha hG cm hcm hr hg
  change (∑ j, logArea (η j) (G j) p) = (n:ℂ)*logArea Prod.fst Prod.snd p at hcount
  rw [logArea_coordinates] at hcount
  simpa only [G,div_eq_mul_inv,one_mul] using hcount

/-- Remark 6.3, first sentence, without any restriction on the first
phase. Completeness is expressed in θ=φ₀η, the parameter of the
normalized cleared polynomial. The product and its nodes and gain are
transported by `MeanSteps.axial_node_gain_rescale`. -/
theorem arbitrary_first_phase_area (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*n-1) → Pair → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0)
    (hroots : ∀ᶠ s in 𝓝 p,
      (clearedAxial (MeanSteps.normalizedPhases phases) s.1 s.2 n).1 =
        C (clearedAxial (MeanSteps.normalizedPhases phases) s.1 s.2 n).1.leadingCoeff *
          ∏ j, (X-C (phases 0*η j s))) :
    (∑ j, logArea (η j)
      (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p) =
      n/(p.1*p.2) := by
  -- Remark 6.3: absorb the fixed first phase in η, apply the
  -- normalized proof, and use d log(cη)=d log η.
  have hc : phases 0 ≠ 0 := hp 0 hn
  let θ : Fin (2*n-1) → Pair → ℂ := fun j s => phases 0*η j s
  have hθ : ∀ j, AnalyticAt ℂ (θ j) p ∧ θ j p ≠ 0 := by
    intro j
    exact ⟨analyticAt_const.mul (ha j).1, mul_ne_zero hc (ha j).2⟩
  have hsum := arbitrary_phase_area (MeanSteps.normalizedPhases phases) n hn
    (MeanSteps.normalizedPhases_ne_zero phases n hp hc)
    (MeanSteps.normalizedPhases_zero phases hc) p hp₀ θ hθ hroots
  have heach (j : Fin (2*n-1)) :
      logArea (θ j) (fun s => (axialProduct (MeanSteps.normalizedPhases phases)
        n s.1 s.2 (θ j s)) 1 1) p =
      logArea (η j) (fun s => (axialProduct phases n s.1 s.2 (η j s)) 1 1) p := by
    simp only [θ, MeanSteps.axialProduct_rescale phases hc]
    exact MeanSteps.area_rescale_parameter _ _ p (phases 0) hc (ha j).1.differentiableAt
  simpa only [heach] using hsum

/-- Local roots counted with multiplicity, not just a set of distinct roots. -/
def NodeCharts (f : Flux) (p : Pair) (η : Fin (2*f.q-1) → Pair → ℂ) : Prop :=
  (∀ j, AnalyticAt ℂ (η j) p ∧ η j p ≠ 0) ∧
  ∀ᶠ a in 𝓝 p, nodePolynomial f a.1 a.2 =
    C (nodePolynomial f a.1 a.2).leadingCoeff * ∏ j, (X-C (η j a))

/-- Proposition 6.2, Step 4, summed over the locally analytic node charts. -/
lemma return_area_square_roots (f : Flux) (p : Pair)
    (η : Fin (2*f.q-1) → Pair → ℂ) (hη : NodeCharts f p η)
    (a b : Fin (2*f.q-1) → Pair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = axialGain f s.1 s.2 (η j s))) :
    (∑ j, (logArea (a j) (b j) p +
      logArea (fun s => -a j s) (fun s => -b j s) p)) =
    (f.q:ℂ)*(∑ j, logArea (η j) (fun s => axialGain f s.1 s.2 (η j s)) p) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact ProveWalk.square_root_choices_area f.q (η j) (a j) (b j)
    (fun s => axialGain f s.1 s.2 (η j s)) p
    (hη.1 j).1.differentiableAt (hab j).1.differentiableAt
    (hab j).2.1.differentiableAt (hη.1 j).2
    (hab j).2.2.1 (hab j).2.2.2.1 (hab j).2.2.2.2

/-- Proposition 6.2, both area identities, with multiplicity and both signs. -/
theorem return_area (f : Flux) (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → Pair → ℂ) (hη : NodeCharts f p η)
    (a b : Fin (2*f.q-1) → Pair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = axialGain f s.1 s.2 (η j s))) :
    (∑ j, logArea (η j) (fun s => axialGain f s.1 s.2 (η j s)) p) =
      2*f.q/(p.1*p.2) ∧
    (∑ j, (logArea (a j) (b j) p +
      logArea (fun s => -a j s) (fun s => -b j s) p)) =
      2*(f.q:ℂ)^2/(p.1*p.2) := by
  -- Proposition 6.2, Steps 1--3 in axial coordinates, pulled back by
  -- (u,z) ↦ (u*z,z/u), whose logarithmic area is twice the original.
  have hnodes : (∑ j, logArea (η j)
      (fun s => axialGain f s.1 s.2 (η j s)) p) = 2*f.q/(p.1*p.2) := by
    classical
    let F := ProveWalk.axialCoordinates
    let q := F p
    have hq : q.1 ≠ 0 ∧ q.2 ≠ 0 := ⟨mul_ne_zero hp.1 hp.2,div_ne_zero hp.2 hp.1⟩
    obtain ⟨G,hGp,hGa,hRight,hLeft⟩ := ProveWalk.axialCoordinates_local_inverse p hp
    change G q = p at hGp
    change AnalyticAt ℂ G q at hGa
    let θ : Fin (2*f.q-1) → Pair → ℂ := fun j => η j ∘ G
    have hθ : ∀ j, AnalyticAt ℂ (θ j) q ∧ θ j q ≠ 0 := by
      intro j
      refine ⟨(hη.1 j).1.comp_of_eq hGa hGp,?_⟩
      simpa only [θ,Function.comp_apply,hGp] using (hη.1 j).2
    have hGt : Tendsto G (𝓝 q) (𝓝 p) := by
      simpa only [hGp] using hGa.continuousAt.tendsto
    have hr : ∀ᶠ s in 𝓝 q,
        (clearedAxial (fun j => omega f^j) s.1 s.2 f.q).1 =
        C (clearedAxial (fun j => omega f^j) s.1 s.2 f.q).1.leadingCoeff*
          ∏ j, (X-C (θ j s)) := by
      filter_upwards [hGt hη.2,hRight] with s hs hsF
      change (clearedAxial (fun j => omega f^j)
        (ProveWalk.axialCoordinates (G s)).1 (ProveWalk.axialCoordinates (G s)).2 f.q).1 =
        C (clearedAxial (fun j => omega f^j)
          (ProveWalk.axialCoordinates (G s)).1 (ProveWalk.axialCoordinates (G s)).2 f.q).1.leadingCoeff*
          ∏ j, (X-C (θ j s)) at hs
      rwa [hsF] at hs
    have hφ : ∀ j, j < f.q → omega f^j ≠ 0 :=
      fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
    have hsum := arbitrary_phase_area (fun j => omega f^j) f.q f.q_pos hφ (by simp)
      q hq θ hθ hr
    have heach : ∀ j, logArea (η j) (fun s => axialGain f s.1 s.2 (η j s)) p =
        logArea (θ j) (fun s => (axialProduct (fun j => omega f^j) f.q
          s.1 s.2 (θ j s)) 1 1) q*(2*p.2/p.1) := by
      intro j
      have hroot := (local_factor_root _
        (fun s => (clearedAxial (fun j => omega f^j) s.1 s.2 f.q).1) q θ hr j).eq_of_nhds
      obtain ⟨hG,hG0⟩ := axial_gain_chart_regular (fun j => omega f^j) f.q f.q_pos hφ
        (by simp) q hq (θ j) (hθ j).1 (hθ j).2 hroot
      have he : η j =ᶠ[𝓝 p] (θ j ∘ F) := by
        filter_upwards [hLeft] with s hs
        change G (F s) = s at hs
        simp only [θ,Function.comp_apply,hs]
      have hg : (fun s => axialGain f s.1 s.2 (η j s)) =ᶠ[𝓝 p]
          ((fun s => (axialProduct (fun j => omega f^j) f.q s.1 s.2 (θ j s)) 1 1) ∘ F) := by
        filter_upwards [he] with s hs
        rw [hs]
        rfl
      rw [show logArea (η j) (fun s => axialGain f s.1 s.2 (η j s)) p =
          logArea (θ j ∘ F)
            ((fun s => (axialProduct (fun j => omega f^j) f.q s.1 s.2 (θ j s)) 1 1) ∘ F) p from
        ProveWalk.areaCoefficient_congr _ _ _ _ p he hg]
      exact ProveWalk.areaCoefficient_axialCoordinates _ _ p hp.1
        (hθ j).1.differentiableAt hG.differentiableAt
    simp_rw [heach]
    rw [← Finset.sum_mul,hsum]
    dsimp [q,F,ProveWalk.axialCoordinates]
    field_simp [hp.1,hp.2]
    <;> ring
  -- Step 4 is the actual differentiated square-root calculation, with both signs.
  refine ⟨hnodes, ?_⟩
  rw [return_area_square_roots f p η hη a b hab, hnodes]
  ring

/-- Remark 6.3: straight node and all the remaining phase-free nodes. -/
theorem phase_free_nodes (n : ℕ) (hn : 1 ≤ n) (a b η : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) :
    (axialProduct (fun _ => 1) n a b a) 0 1 = 0 ∧
    (axialProduct (fun _ => 1) n a b a) 1 1 = b^n ∧
    (η ≠ a → (axialProduct (fun _ => 1) n a b η) 0 1 = 0 →
      (axialProduct (fun _ => 1) n a b η) 1 1 = 1 ∨
      (axialProduct (fun _ => 1) n a b η) 1 1 = -1) := by
  -- Remark 6.3: the straight launch stays on the forward axis.
  have hstep01 : (axialStep a b a) 0 1 = 0 := by
    simp [axialStep, axialFirst, axialSecond, Matrix.mul_apply, Fin.sum_univ_two, ha]
  have hstep11 : (axialStep a b a) 1 1 = b := by
    simp [axialStep, axialFirst, axialSecond, Matrix.mul_apply, Fin.sum_univ_two]
  have hstraight : ∀ k : ℕ,
      (axialProduct (fun _ => 1) k a b a) 0 1 = 0 ∧
      (axialProduct (fun _ => 1) k a b a) 1 1 = b^k := by
    intro k
    induction k with
    | zero => simp [axialProduct, ordered]
    | succ k ih =>
      change (axialStep a b (1*a)*axialProduct (fun _ => 1) k a b a) 0 1 = 0 ∧
        (axialStep a b (1*a)*axialProduct (fun _ => 1) k a b a) 1 1 = b^(k+1)
      simp only [one_mul, Matrix.mul_apply, Fin.sum_univ_two, hstep01, hstep11,
        ih.1, ih.2, mul_zero, zero_mul, add_zero, zero_add, pow_succ', and_self]
  refine ⟨(hstraight n).1, (hstraight n).2, ?_⟩
  intro hηa hnode
  let A := axialStep a b η
  have hpower (k : ℕ) : axialProduct (fun _ => 1) k a b η = A^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change axialStep a b (1*η)*axialProduct (fun _ => 1) k a b η = _
      rw [one_mul, ih, pow_succ']
  rw [hpower] at hnode ⊢
  -- The launch and its first image are independent away from η=a.
  have hA01 : A 0 1 ≠ 0 := by
    have h : 1-η/a ≠ 0 := by
      intro he
      have hdiv : η/a = 1 := by linear_combination -he
      exact hηa ((div_eq_one_iff_eq ha).mp hdiv)
    simpa [A, axialStep, axialFirst, axialSecond, Matrix.mul_apply,
      Fin.sum_univ_two] using mul_ne_zero h hb
  -- Commutation makes both independent vectors eigenvectors with the same gain.
  have hcomm := congrArg (fun M : Mat₂ ℂ => M 0 1) (Commute.self_pow A n).eq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hnode, mul_zero,
    zero_mul, zero_add, add_zero] at hcomm
  have hequal : (A^n) 1 1 = (A^n) 0 0 :=
    mul_left_cancel₀ hA01 (by simpa [mul_comm] using hcomm)
  have hdet : (A^n).det = 1 := by
    rw [Matrix.det_pow, show A.det = 1 from (axial_updates a b η ha hb hη).2.2,
      one_pow]
  rw [Matrix.det_fin_two, hnode, zero_mul, sub_zero, ← hequal] at hdet
  have hsq : ((A^n) 1 1)^2 = (1:ℂ)^2 := by simpa [pow_two] using hdet
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Remark 6.3: every non-straight analytic phase-free node contributes
zero logarithmic area. The surviving gain is locally a constant sign. -/
theorem phase_free_other_area (n : ℕ) (hn : 1 ≤ n) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (η : Pair → ℂ)
    (hη : AnalyticAt ℂ η p) (hη0 : η p ≠ 0) (hne : η p ≠ p.1)
    (hnode : ∀ᶠ s in 𝓝 p, (axialProduct (fun _ => 1) n s.1 s.2 (η s)) 0 1 = 0) :
    logArea η (fun s => (axialProduct (fun _ => 1) n s.1 s.2 (η s)) 1 1) p = 0 := by
  -- Remark 6.3, the words "contributing zero area": shrink to retain
  -- a non-straight nonzero node. The existing ±1 classification and
  -- continuity make the gain locally constant, whose derivative is zero.
  let G : Pair → ℂ := fun s => (axialProduct (fun _ => 1) n s.1 s.2 (η s)) 1 1
  have hphase : ∀ j, j < n → (1:ℂ) ≠ 0 := fun _ _ => one_ne_zero
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := axial_degrees (fun _ => 1) n hn hphase rfl
  have hroot : (clearedAxial (fun _ => 1) p.1 p.2 n).1.eval (η p) = 0 := by
    rw [((hd p.1 p.2 hp.1 hp.2).2.2.2.2.2.2 (η p) hη0).1,
      hnode.self_of_nhds,mul_zero]
  have hG : ContinuousAt G p :=
    (axial_gain_chart_regular (fun _ => 1) n hn hphase rfl p hp η hη hη0 hroot).1.continuousAt
  have hnonstraight : ∀ᶠ s in 𝓝 p, η s ≠ s.1 := by
    have hh := (hη.continuousAt.sub continuous_fst.continuousAt).eventually_ne (sub_ne_zero.mpr hne)
    filter_upwards [hh] with s hs
    exact sub_ne_zero.mp hs
  have hsign : ∀ᶠ s in 𝓝 p, G s = 1 ∨ G s = -1 := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
      continuous_snd.continuousAt.eventually_ne hp.2,
      hη.continuousAt.eventually_ne hη0,hnonstraight,hnode] with s hs1 hs2 hsη hsa hsnode
    exact (phase_free_nodes n hn s.1 s.2 (η s) hs1 hs2 hsη).2.2 hsa hsnode
  exact MeanSteps.sign_gain_area_zero η G p hG hsign

/-- Remark 6.3: interpolation formula away from a repeated transfer root. -/
theorem phase_free_interpolation (n : ℕ) (hn : 1 ≤ n) (a b η lam₁ lam₂ : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0)
    (h₁ : (axialStep a b η).charpoly.eval lam₁ = 0)
    (h₂ : (axialStep a b η).charpoly.eval lam₂ = 0)
    (hne : lam₁ ≠ lam₂) :
    ((axialStep a b η)^n) 0 1 =
      (axialStep a b η) 0 1*(lam₁^n-lam₂^n)/(lam₁-lam₂) := by
  -- Remark 6.3, displayed interpolation formula at the distinct transfer roots.
  exact ProveWalk.offDiagonal_interpolation (axialStep a b η) lam₁ lam₂ h₁ h₂ hne n

/-- Remark 6.3, the straight node carries the entire area and is generically simple. -/
theorem phase_free_straight_area (n : ℕ) (hn : 1 ≤ n) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    logArea (fun s : Pair => s.1)
      (fun s => (axialProduct (fun _ => 1) n s.1 s.2 s.1) 1 1) p = n/(p.1*p.2) ∧
    (p.2^(2*n) ≠ 1 →
      deriv (fun η => (axialProduct (fun _ => 1) n p.1 p.2 η) 0 1) p.1 ≠ 0) := by
  -- Remark 6.3: the straight node has eta=a and gain=b^n, hence all n
  -- units of logarithmic area. The identities need only hold near p.
  have heq : (fun s : Pair => (axialProduct (fun _ => 1) n s.1 s.2 s.1) 1 1)
      =ᶠ[𝓝 p] (fun s => s.2^n) := by
    filter_upwards [(continuous_fst.continuousAt.eventually_ne hp.1),
      (continuous_snd.continuousAt.eventually_ne hp.2)] with s hs₁ hs₂
    exact (phase_free_nodes n hn s.1 s.2 s.1 hs₁ hs₂ hs₁).2.1
  have hdpow := (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).pow n
  have hdfst := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  refine ⟨?_, ?_⟩
  · unfold logArea
    dsimp only
    rw [heq.fderiv_eq, heq.eq_of_nhds, hdpow.fderiv, hdfst.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.fst,
      ContinuousLinearMap.snd, smul_eq_mul, mul_zero, zero_mul, sub_zero,
      one_mul, nsmul_eq_mul]
    have hpow : p.2^n = p.2^(n-1)*p.2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    field_simp [hp.1, hp.2, pow_ne_zero _ hp.2]
    <;> ring <;> norm_num [ContinuousLinearMap.fst, ContinuousLinearMap.snd]
  · intro hgeneric
    let A : ℂ → Mat₂ ℂ := fun η => axialStep p.1 p.2 η
    have hpower (η : ℂ) (k : ℕ) :
        axialProduct (fun _ => 1) k p.1 p.2 η = A η^k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change axialStep p.1 p.2 (1*η)*axialProduct (fun _ => 1) k p.1 p.2 η = _
        rw [one_mul, ih, pow_succ']
    have ht (η : ℂ) : (A η).trace =
        p.2⁻¹+(1-η/p.1)*(p.1-η⁻¹)+p.2 := by
      simp [A, axialStep, axialFirst, axialSecond, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
    have hta : AnalyticAt ℂ (fun η => (A η).trace) p.1 := by
      simp_rw [ht]
      exact (analyticAt_const.add
        ((analyticAt_const.sub (analyticAt_id.div analyticAt_const hp.1)).mul
          (analyticAt_const.sub (analyticAt_id.inv hp.1)))).add analyticAt_const
    have hfa := ProveWalk.powerFactor_analytic (fun η => (A η).trace)
      (fun _ => 1) p.1 hta analyticAt_const n
    have hA01 : HasDerivAt (fun η => (A η) 0 1) (-p.2/p.1) p.1 := by
      convert ((hasDerivAt_const p.1 (1:ℂ)).sub
        ((hasDerivAt_id p.1).div_const p.1)).mul_const p.2 using 1
      · funext η
        simp [A, axialStep, axialFirst, axialSecond, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
    have hA0 : (A p.1) 0 1 = 0 := by
      simp [A, axialStep, axialFirst, axialSecond, Matrix.mul_apply,
        Fin.sum_univ_two, hp.1]
    have hfactor : (fun η => (axialProduct (fun _ => 1) n p.1 p.2 η) 0 1)
        =ᶠ[𝓝 p.1] (fun η => (A η) 0 1*ProveWalk.powerFactor (A η).trace 1 n) := by
      filter_upwards [eventually_ne_nhds hp.1] with η hη
      rw [hpower, ProveWalk.offDiagonal_factor,
        show (A η).det = 1 from (axial_updates p.1 p.2 η hp.1 hp.2 hη).2.2]
    -- Polynomial interpolation gives the second factor at the straight node.
    -- Its numerator is nonzero exactly under the stated generic condition.
    have hnum : (p.2⁻¹)^n-p.2^n ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      apply hgeneric
      calc
        p.2^(2*n) = p.2^n*p.2^n := by rw [two_mul, pow_add]
        _ = (p.2⁻¹)^n*p.2^n := by rw [he]
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp.2, one_pow]
    have hne : p.2⁻¹ ≠ p.2 := by
      intro h
      exact hnum (by rw [h]; ring)
    have hf0 : ProveWalk.powerFactor (A p.1).trace 1 n ≠ 0 := by
      rw [ht]
      simp only [div_self hp.1, sub_self, zero_mul, add_zero]
      rw [← inv_mul_cancel₀ hp.2,
        ProveWalk.powerFactor_roots p.2⁻¹ p.2 hne n]
      exact div_ne_zero hnum (sub_ne_zero.mpr hne)
    have hwhole := (hA01.mul hfa.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      hfactor
    rw [hwhole.deriv, hA0, zero_mul, add_zero]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hp.2) hp.1) hf0

end Preprint
end HarperSquare





