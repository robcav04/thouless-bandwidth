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

abbrev Pair := ℂ × ℂ

/-- First and second triangular updates of (6.1), in the order (y₋,y₊). -/
def axialFirst (a b η : ℂ) : Mat₂ ℂ := !![1, 0; a-η⁻¹, b]
def axialSecond (a b η : ℂ) : Mat₂ ℂ := !![b⁻¹, 1-η/a; 0, 1]
def axialStep (a b η : ℂ) : Mat₂ ℂ := axialSecond a b η * axialFirst a b η
def axialProduct (phases : ℕ → ℂ) (n : ℕ) (a b η : ℂ) : Mat₂ ℂ :=
  ordered (fun j => axialStep a b (phases j*η)) n
def axialTransfer (f : Flux) (u z η : ℂ) : Mat₂ ℂ :=
  axialProduct (fun j => omega f^j) f.q (u*z) (z/u) η
def backwardNode (f : Flux) (u z η : ℂ) : Prop :=
  η ≠ 0 ∧ (axialTransfer f u z η) 0 1 = 0
def axialGain (f : Flux) (u z η : ℂ) : ℂ := (axialTransfer f u z η) 1 1

/-- Proposition 6.1: triangular updates, unit determinant, and axial trace. -/
theorem axial_updates (a b η : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) :
    (axialFirst a b η).det = b ∧ (axialSecond a b η).det = b⁻¹ ∧
    (axialStep a b η).det = 1 := by
  -- Proposition 6.1: the two triangular determinants multiply to one.
  have hfirst : (axialFirst a b η).det = b := by
    simp [axialFirst, Matrix.det_fin_two]
  have hsecond : (axialSecond a b η).det = b⁻¹ := by
    simp [axialSecond, Matrix.det_fin_two]
  refine ⟨hfirst, hsecond, ?_⟩
  rw [axialStep, Matrix.det_mul, hsecond, hfirst, inv_mul_cancel₀ hb]

/-- Proposition 6.1: each axial step is a product of two triangular factors with
determinants b and b⁻¹, so it has determinant one, and so has their ordered product. -/
lemma axialProduct_det (phases : ℕ → ℂ) (n : ℕ) (a b η : ℂ) (hb : b ≠ 0) :
    (axialProduct phases n a b η).det = 1 := by
  induction n with
  | zero => simp [axialProduct, ordered]
  | succ n ih =>
    change (axialStep a b (phases n*η)*axialProduct phases n a b η).det = 1
    rw [Matrix.det_mul, ih, mul_one]
    rw [axialStep, Matrix.det_mul]
    simp [axialFirst, axialSecond, Matrix.det_fin_two, hb]

/-- Proposition 6.1, Laurent identity, including u = ±i. -/
theorem axial_trace (f : Flux) (u z η : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hη : η ≠ 0) :
    (axialTransfer f u z η).det = 1 ∧
    (axialTransfer f u z η).trace = D f u z - η^f.q - η^(-(f.q:ℤ)) := by
  -- Proposition 6.1: determinant one precedes the Laurent trace argument.
  refine ⟨axialProduct_det _ _ _ _ _ (div_ne_zero hz hu), ?_⟩
  -- The Landau pulse eigenmode gives the east-wrap eigenvalue at every
  -- physical tick root. Varying the east wrap supplies infinitely many z;
  -- finite-root Laurent continuation then extends in eta and u, including ±i.
  rw [_root_.zpow_neg,zpow_natCast]
  simpa only [axialTransfer,axialProduct,axialStep,axialFirst,axialSecond,
    ProveWalk.landauTransfer,ProveWalk.landauTransferStep] using
      ProveWalk.landau_trace_complex f u z η hu hz hη

/-- Proposition 6.1: the two square-root choices of every backward node. -/
theorem free_wraps (f : Flux) (u z η : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hnode : backwardNode f u z η) :
    axialGain f u z η ≠ 0 ∧
    D f u z = η^f.q + η^(-(f.q:ℤ)) + axialGain f u z η + (axialGain f u z η)⁻¹ ∧
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a*b = η^f.q ∧ b/a = axialGain f u z η ∧
      D f u z = hop a*hop b ∧
      ∀ a' b' : ℂ, a'*b' = η^f.q → b'/a' = axialGain f u z η →
        (a',b') = (a,b) ∨ (a',b') = (-a,-b) := by
  -- Proposition 6.1: at a node the launch is an eigenvector; determinant
  -- one makes its gain nonzero and the other eigenvalue its reciprocal.
  have hdet := (axial_trace f u z η hu hz hnode.1).1
  rw [Matrix.det_fin_two, hnode.2, zero_mul, sub_zero] at hdet
  have hG : axialGain f u z η ≠ 0 := by
    intro h
    change (axialTransfer f u z η) 1 1 = 0 at h
    simp [h] at hdet
  have h00 : (axialTransfer f u z η) 0 0 = (axialGain f u z η)⁻¹ := by
    apply mul_right_cancel₀ hG
    rw [inv_mul_cancel₀ hG]
    exact hdet
  have htr : (axialTransfer f u z η).trace =
      (axialGain f u z η)⁻¹+axialGain f u z η := by
    rw [Matrix.trace_fin_two, h00]
    rfl
  have hD : D f u z = η^f.q+η^(-(f.q:ℤ))+
      axialGain f u z η+(axialGain f u z η)⁻¹ := by
    have ht := (axial_trace f u z η hu hz hnode.1).2
    rw [htr] at ht
    linear_combination -ht
  refine ⟨hG, hD, ?_⟩
  -- Solve the two wrap equations by a square root. Its two signs give
  -- exactly the simultaneous sign choices in the displayed free-wrap formula.
  have hηq : η^f.q ≠ 0 := pow_ne_zero _ hnode.1
  obtain ⟨a, ha2⟩ := IsAlgClosed.exists_pow_nat_eq
    (η^f.q/axialGain f u z η) (by decide : 0 < 2)
  have ha : a ≠ 0 := by
    intro h
    have hnonzero := div_ne_zero hηq hG
    apply hnonzero
    simpa [h] using ha2.symm
  have hGa : axialGain f u z η*a^2 = η^f.q := by
    rw [ha2]
    field_simp [hG]
    <;> ring
  have hab : a*(axialGain f u z η*a) = η^f.q := by
    linear_combination hGa
  have hratio : (axialGain f u z η*a)/a = axialGain f u z η := by
    field_simp [ha]
    <;> ring
  have hfree : D f u z = hop a*hop (axialGain f u z η*a) := by
    rw [hD, show η^(-(f.q:ℤ)) = (η^f.q)⁻¹ by simp, ← hab]
    unfold hop
    field_simp [ha, hG]
    <;> ring
  refine ⟨a, axialGain f u z η*a, ha, mul_ne_zero hG ha, hab, hratio, hfree, ?_⟩
  intro a' b' hp' hr'
  have ha' : a' ≠ 0 := by
    intro h
    exact hηq (by simpa [h] using hp'.symm)
  have hb' : b' = axialGain f u z η*a' := (div_eq_iff ha').mp hr'
  have hs : a'^2 = a^2 := by
    apply mul_left_cancel₀ hG
    calc
      axialGain f u z η*a'^2 = a'*b' := by rw [hb']; ring
      _ = η^f.q := hp'
      _ = axialGain f u z η*a^2 := hGa.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · left
    exact Prod.ext h (by rw [hb', h])
  · right
    exact Prod.ext h (by rw [hb', h]; ring)

/-- Cleared axial polynomials used in Proposition 6.2, with arbitrary fixed phases. -/
def clearedAxial (phases : ℕ → ℂ) (a b : ℂ) : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (0,1)
  | 1 => (C a-X,1)
  | n+2 =>
    let old := clearedAxial phases a b (n+1)
    let plus := C b*X*old.2 + (X-C ((phases (n+1))⁻¹/a))*old.1
    (C b⁻¹*X*old.1 + (C a-C (phases (n+1))*X)*plus,plus)
def nodePolynomial (f : Flux) (u z : ℂ) : Polynomial ℂ :=
  (clearedAxial (fun j => omega f^j) (u*z) (z/u) f.q).1

/-- The universal localized recurrence specializes to the literal cleared
axial polynomials, with every coefficient and inverse retained. -/
lemma axialModelPair_specializes (phases : ℕ → ℂ) (n : ℕ) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (ProveWalk.axialModelPair phases n).1.map (ProveWalk.axialParameterEval p hp) =
        (clearedAxial phases p.1 p.2 n).1 ∧
    (ProveWalk.axialModelPair phases n).2.map (ProveWalk.axialParameterEval p hp) =
        (clearedAxial phases p.1 p.2 n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ProveWalk.axialModelPair,clearedAxial]
  | one => simp [ProveWalk.axialModelPair,clearedAxial]
  | more n ih₀ ih₁ =>
    constructor <;>
      simp [ProveWalk.axialModelPair,clearedAxial,ih₁.1,ih₁.2,div_eq_mul_inv]

/-- The same cleared recurrence with analytic coefficient and root maps.
This parameterized form supplies the complex implicit-function theorem. -/
lemma clearedAxial_analytic_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (phases : ℕ → ℂ) (n : ℕ) (p : E) (a b η : E → ℂ)
    (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p) (hη : AnalyticAt ℂ η p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) :
    AnalyticAt ℂ (fun s => (clearedAxial phases (a s) (b s) n).1.eval (η s)) p ∧
    AnalyticAt ℂ (fun s => (clearedAxial phases (a s) (b s) n).2.eval (η s)) p := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [clearedAxial, eval_zero, eval_one]; constructor <;> fun_prop
  | one =>
    simp only [clearedAxial, eval_sub, eval_C, eval_X, eval_one]
    constructor <;> fun_prop
  | more n ih₀ ih₁ =>
    let P : E → ℂ := fun s => (clearedAxial phases (a s) (b s) (n+1)).1.eval (η s)
    let Q : E → ℂ := fun s => (clearedAxial phases (a s) (b s) (n+1)).2.eval (η s)
    have hP : AnalyticAt ℂ P p := ih₁.1
    have hQ : AnalyticAt ℂ Q p := ih₁.2
    have hplus : AnalyticAt ℂ (fun s => b s*η s*Q s+
        (η s-(phases (n+1))⁻¹/a s)*P s) p := by fun_prop
    have hminus : AnalyticAt ℂ (fun s => (b s)⁻¹*η s*P s+
        (a s-phases (n+1)*η s)*(b s*η s*Q s+
          (η s-(phases (n+1))⁻¹/a s)*P s)) p := by fun_prop
    constructor
    · simpa only [clearedAxial, P, Q, eval_add, eval_mul, eval_sub, eval_C, eval_X] using hminus
    · simpa only [clearedAxial, P, Q, eval_add, eval_mul, eval_sub, eval_C, eval_X] using hplus

/-- The cleared recurrence is analytic in the two nonzero axial coordinates
and in any analytic node chart; this justifies its differentials in 6.2. -/
lemma clearedAxial_analytic_eval (phases : ℕ → ℂ) (n : ℕ) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (η : Pair → ℂ) (hη : AnalyticAt ℂ η p) :
    AnalyticAt ℂ (fun s => (clearedAxial phases s.1 s.2 n).1.eval (η s)) p ∧
    AnalyticAt ℂ (fun s => (clearedAxial phases s.1 s.2 n).2.eval (η s)) p := by
  have hp₁ := hp.1
  have hp₂ := hp.2
  induction n using Nat.twoStepInduction with
  | zero => simp only [clearedAxial, eval_zero, eval_one]; constructor <;> fun_prop
  | one =>
    simp only [clearedAxial, eval_sub, eval_C, eval_X, eval_one]
    constructor <;> fun_prop
  | more n ih₀ ih₁ =>
    let P : Pair → ℂ := fun s => (clearedAxial phases s.1 s.2 (n+1)).1.eval (η s)
    let Q : Pair → ℂ := fun s => (clearedAxial phases s.1 s.2 (n+1)).2.eval (η s)
    have hP : AnalyticAt ℂ P p := ih₁.1
    have hQ : AnalyticAt ℂ Q p := ih₁.2
    have hplus : AnalyticAt ℂ (fun s : Pair => s.2*η s*Q s+
        (η s-(phases (n+1))⁻¹/s.1)*P s) p := by fun_prop
    have hminus : AnalyticAt ℂ (fun s : Pair => s.2⁻¹*η s*P s+
        (s.1-phases (n+1)*η s)*(s.2*η s*Q s+
          (η s-(phases (n+1))⁻¹/s.1)*P s)) p := by fun_prop
    constructor
    · simpa only [clearedAxial, P, Q, eval_add, eval_mul, eval_sub, eval_C, eval_X] using hminus
    · simpa only [clearedAxial, P, Q, eval_add, eval_mul, eval_sub, eval_C, eval_X] using hplus

/-- Proposition 6.2: a simple root of either cleared polynomial has a
complex-analytic local node chart in both axial coordinates. -/
lemma clearedAxial_simple_root_chart (phases : ℕ → ℂ) (n : ℕ) (forward : Bool)
    (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (z : ℂ)
    (hz : (if forward then (clearedAxial phases p.1 p.2 n).2
      else (clearedAxial phases p.1 p.2 n).1).eval z = 0)
    (hd : (if forward then (clearedAxial phases p.1 p.2 n).2
      else (clearedAxial phases p.1 p.2 n).1).derivative.eval z ≠ 0) :
    ∃ η : Pair → ℂ, η p = z ∧ AnalyticAt ℂ η p ∧
      (∀ᶠ s in 𝓝 p, (if forward then (clearedAxial phases s.1 s.2 n).2
        else (clearedAxial phases s.1 s.2 n).1).eval (η s) = 0) := by
  let P : Pair → Polynomial ℂ := fun s => if forward then (clearedAxial phases s.1 s.2 n).2
    else (clearedAxial phases s.1 s.2 n).1
  let A : Pair × ℂ → ℂ := fun s => (P s.1).eval s.2
  have hA : AnalyticAt ℂ A (p,z) := by
    have ha : AnalyticAt ℂ (fun s : Pair × ℂ => s.1.1) (p,z) := by fun_prop
    have hb : AnalyticAt ℂ (fun s : Pair × ℂ => s.1.2) (p,z) := by fun_prop
    have he : AnalyticAt ℂ (fun s : Pair × ℂ => s.2) (p,z) := analyticAt_snd
    have h := clearedAxial_analytic_eval_comp phases n (p,z)
      (fun s : Pair × ℂ => s.1.1) (fun s => s.1.2) (fun s => s.2)
      ha hb he hp.1 hp.2
    cases forward
    · exact h.1
    · exact h.2
  have hroot : A (p,z) = 0 := hz
  have hderiv : HasDerivAt (fun w : ℂ => A (p,w)) ((P p).derivative.eval z) z :=
    (P p).hasDerivAt z
  obtain ⟨η,hη,hηa,hηr,hηu⟩ := ProveWalk.analytic_simple_root_complex
    A p z ((P p).derivative.eval z) hA hroot hderiv hd
  exact ⟨η,hη,hηa,hηr⟩

/-- A local factorization into node charts makes every indexed chart a root,
including repeated charts; no simple-root hypothesis is used. -/
lemma local_factor_root (m : ℕ) (P : Pair → Polynomial ℂ) (p : Pair)
    (η : Fin m → Pair → ℂ)
    (hroots : ∀ᶠ s in 𝓝 p, P s = C (P s).leadingCoeff*∏ j, (X-C (η j s)))
    (j : Fin m) : (fun s => (P s).eval (η j s)) =ᶠ[𝓝 p] (fun _ => 0) := by
  classical
  filter_upwards [hroots] with s hs
  rw [hs]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hz : (∏ k, (η j s-η k s)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [hz, mul_zero]

/-- §6: the degree count announced before Proposition 6.2, proved by the
induction of its Step 1. -/
theorem axial_degrees (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1) :
    ∃ cMinus cPlus cZero : ℂ, cMinus ≠ 0 ∧ cPlus ≠ 0 ∧ cZero ≠ 0 ∧
      ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      let pol := clearedAxial phases a b n
      pol.1.natDegree = 2*n-1 ∧ pol.2.natDegree = 2*n-2 ∧
      pol.1.leadingCoeff = cMinus ∧ pol.2.leadingCoeff = cPlus ∧
      pol.2.eval 0 = cZero ∧ pol.1.eval 0 = a*cZero ∧
      ∀ η : ℂ, η ≠ 0 →
        pol.1.eval η = a*η^(n-1)/b*(axialProduct phases n a b η) 0 1 ∧
        pol.2.eval η = η^(n-1)/b*(axialProduct phases n a b η) 1 1 := by
  -- Proposition 6.2, Step 1: the highest terms come successively from
  -- X*y_minus and -phase*X*y_plus; at zero the same two updates preserve
  -- a constant forward coefficient and a times that backward coefficient.
  revert hn hp
  induction n using Nat.twoStepInduction with
  | zero => intro hn hp; omega
  | one =>
    intro hn hp
    refine ⟨-1, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro a b ha hb
    dsimp only [clearedAxial]
    have hdeg : (C a-X : Polynomial ℂ).natDegree = 1 := by
      rw [show C a-X = -(X-C a) by ring, natDegree_neg, natDegree_X_sub_C]
    have hlc : (C a-X : Polynomial ℂ).leadingCoeff = -1 := by
      rw [show C a-X = -(X-C a) by ring, leadingCoeff_neg, leadingCoeff_X_sub_C]
    refine ⟨by simpa using hdeg, by simp, hlc, by simp, by simp, by simp, ?_⟩
    intro η hη
    simp [axialProduct, ordered, h0, axialStep, axialFirst, axialSecond,
      Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    field_simp [ha, hb]
    <;> ring
  | more n ih₀ ih₁ =>
    intro hn hp
    obtain ⟨cm, cp, cz, hcm, hcp, hcz, ih⟩ := ih₁ (by omega)
      (fun j hj => hp j (by omega))
    have hφ : phases (n+1) ≠ 0 := hp (n+1) (by omega)
    refine ⟨-phases (n+1)*cm, cm, -(phases (n+1))⁻¹*cz,
      mul_ne_zero (neg_ne_zero.mpr hφ) hcm, hcm,
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hφ)) hcz, ?_⟩
    intro a b ha hb
    rcases ih a b ha hb with ⟨hdm, hdp, hlm, hlp, hzp, hzm, heval⟩
    let old := clearedAxial phases a b (n+1)
    let plus := C b*X*old.2+(X-C ((phases (n+1))⁻¹/a))*old.1
    let minus := C b⁻¹*X*old.1+(C a-C (phases (n+1))*X)*plus
    change minus.natDegree = 2*(n+2)-1 ∧ plus.natDegree = 2*(n+2)-2 ∧
      minus.leadingCoeff = -phases (n+1)*cm ∧ plus.leadingCoeff = cm ∧
      plus.eval 0 = -(phases (n+1))⁻¹*cz ∧
      minus.eval 0 = a*(-(phases (n+1))⁻¹*cz) ∧ _
    have hm0 : old.1 ≠ 0 := leadingCoeff_ne_zero.mp (by simpa [old, hlm] using hcm)
    have hp0 : old.2 ≠ 0 := leadingCoeff_ne_zero.mp (by simpa [old, hlp] using hcp)
    have hsmall : (C b*X*old.2).natDegree = 2*n+1 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hb) X_ne_zero) hp0,
        natDegree_C_mul_X _ hb]
      dsimp only [old]
      rw [hdp]
      omega
    have hlarge : ((X-C ((phases (n+1))⁻¹/a))*old.1).natDegree = 2*n+2 := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hm0, natDegree_X_sub_C]
      dsimp only [old]
      rw [hdm]
      omega
    have hlt : (C b*X*old.2).natDegree <
        ((X-C ((phases (n+1))⁻¹/a))*old.1).natDegree := by omega
    have hdplus : plus.natDegree = 2*n+2 := by
      exact (natDegree_add_eq_right_of_natDegree_lt hlt).trans hlarge
    have hlplus : plus.leadingCoeff = cm := by
      dsimp only [plus]
      rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
        leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
      exact hlm
    have hplus0 : plus ≠ 0 := leadingCoeff_ne_zero.mp (by rwa [hlplus])
    have hlinearDeg : (C a-C (phases (n+1))*X : Polynomial ℂ).natDegree = 1 := by
      apply (natDegree_sub_eq_right_of_natDegree_lt ?_).trans
        (natDegree_C_mul_X _ hφ)
      rw [natDegree_C, natDegree_C_mul_X _ hφ]
      decide
    have hlinearLC : (C a-C (phases (n+1))*X : Polynomial ℂ).leadingCoeff =
        -phases (n+1) := by
      rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (show
        (C a : Polynomial ℂ).natDegree < (C (phases (n+1))*X).natDegree by
          rw [natDegree_C, natDegree_C_mul_X _ hφ]; decide)), leadingCoeff_C_mul_X]
    have hlinear0 : (C a-C (phases (n+1))*X : Polynomial ℂ) ≠ 0 :=
      leadingCoeff_ne_zero.mp (by rw [hlinearLC]; exact neg_ne_zero.mpr hφ)
    have hsmall' : (C b⁻¹*X*old.1).natDegree = 2*n+2 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hb)) X_ne_zero) hm0,
        natDegree_C_mul_X _ (inv_ne_zero hb)]
      dsimp only [old]
      rw [hdm]
      omega
    have hlarge' : ((C a-C (phases (n+1))*X)*plus).natDegree = 2*n+3 := by
      rw [natDegree_mul hlinear0 hplus0, hlinearDeg, hdplus]
      omega
    have hlt' : (C b⁻¹*X*old.1).natDegree <
        ((C a-C (phases (n+1))*X)*plus).natDegree := by omega
    have hdminus : minus.natDegree = 2*n+3 :=
      (natDegree_add_eq_right_of_natDegree_lt hlt').trans hlarge'
    have hlminus : minus.leadingCoeff = -phases (n+1)*cm := by
      dsimp only [minus]
      rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt'),
        leadingCoeff_mul, hlinearLC, hlplus]
    have hzplus : plus.eval 0 = -(phases (n+1))⁻¹*cz := by
      dsimp only [plus, old]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, mul_zero,
        zero_mul, zero_sub, zero_add, hzp, hzm]
      field_simp [ha]
      <;> ring
    have hzminus : minus.eval 0 = a*(-(phases (n+1))⁻¹*cz) := by
      dsimp only [minus]
      simp [hzplus]
    refine ⟨by omega, by omega, hlminus, hlplus, hzplus, hzminus, ?_⟩
    -- The same cleared recurrences give their relation to the literal
    -- triangular matrix product, preserving every nonzero node.
    intro η hη
    change minus.eval η = a*η^(n+2-1)/b*(axialProduct phases (n+2) a b η) 0 1 ∧
      plus.eval η = η^(n+2-1)/b*(axialProduct phases (n+2) a b η) 1 1
    obtain ⟨hem, hep⟩ := heval η hη
    have hpow : n+2-1 = n+1 := by omega
    have hpow' : n+1-1 = n := by omega
    rw [hpow'] at hem hep
    have hstep : axialProduct phases (n+2) a b η =
        axialStep a b (phases (n+1)*η)*axialProduct phases (n+1) a b η := rfl
    have hemOld : old.1.eval η = a*η^n/b*(axialProduct phases (n+1) a b η) 0 1 := hem
    have heplus : plus.eval η = η^(n+1)/b*
        (axialProduct phases (n+2) a b η) 1 1 := by
      dsimp only [plus, old]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, hem, hep]
      simp only [hstep, axialStep, axialFirst, axialSecond,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [ha, hb, hη, hφ]
      <;> ring
    refine ⟨?_, by simpa only [hpow] using heplus⟩
    dsimp only [minus]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, heplus, hemOld, hpow]
    simp only [hstep, axialStep, axialFirst, axialSecond,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [ha, hb, hη, hφ]
    <;> ring


end Preprint
end HarperSquare
