import HarperSquare.Core
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The logarithmic two-form algebra in Proposition 6.2, Step 4.
The coefficient is computed using actual complex Frechet derivatives. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def areaCoefficient (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) : ℂ :=
  (fderiv ℂ a p (1,0)*fderiv ℂ b p (0,1)-
    fderiv ℂ a p (0,1)*fderiv ℂ b p (1,0))/(a p*b p)

lemma areaCoefficient_congr (a a' b b' : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') :
    areaCoefficient a b p = areaCoefficient a' b' p := by
  unfold areaCoefficient
  rw [ha.fderiv_eq, hb.fderiv_eq, ha.eq_of_nhds, hb.eq_of_nhds]

/-- Multiplication and division of the wraps give the factor two in Step 4. -/
lemma areaCoefficient_product_ratio (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : DifferentiableAt ℂ a p) (hb : DifferentiableAt ℂ b p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) :
    areaCoefficient (fun s => a s*b s) (fun s => b s/a s) p =
      2*areaCoefficient a b p := by
  have hprod := ha.hasFDerivAt.mul hb.hasFDerivAt
  change HasFDerivAt (fun s => a s*b s) _ p at hprod
  have hinv := (hasFDerivAt_inv ha0).comp p ha.hasFDerivAt
  have hquot := hb.hasFDerivAt.mul hinv
  change HasFDerivAt (b*a⁻¹) _ p at hquot
  have heq : (fun s => b s/a s) = b*a⁻¹ := by
    funext s
    simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  rw [heq]
  unfold areaCoefficient
  rw [hprod.fderiv, hquot.fderiv]
  simp only [Pi.mul_apply, Pi.inv_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  field_simp [ha0, hb0]
  <;> ring

/-- The north wrap eta^q multiplies logarithmic area by q, as in Step 4. -/
lemma areaCoefficient_power_left (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : DifferentiableAt ℂ a p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) (q : ℕ) :
    areaCoefficient (fun s => a s^q) b p = (q:ℂ)*areaCoefficient a b p := by
  have hp := ha.hasFDerivAt.pow q
  unfold areaCoefficient
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [ha0, hb0, pow_ne_zero _ ha0]
    <;> ring

/-- Simultaneously changing both square-root signs preserves the area form. -/
lemma areaCoefficient_both_neg (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : DifferentiableAt ℂ a p) (hb : DifferentiableAt ℂ b p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) :
    areaCoefficient (fun s => -a s) (fun s => -b s) p = areaCoefficient a b p := by
  have hna := ha.hasFDerivAt.neg
  have hnb := hb.hasFDerivAt.neg
  change HasFDerivAt (fun s => -a s) _ p at hna
  change HasFDerivAt (fun s => -b s) _ p at hnb
  unfold areaCoefficient
  rw [hna.fderiv, hnb.fderiv]
  simp only [ContinuousLinearMap.neg_apply]
  field_simp [ha0, hb0]
  <;> ring

/-- Proposition 6.2, Step 2: a pair of roots contributes the same two-form
when the backward and forward root lists are exchanged. -/
lemma areaCoefficient_root_pair (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : DifferentiableAt ℂ a p) (hb : DifferentiableAt ℂ b p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) (hba : b p-a p ≠ 0) :
    areaCoefficient a (fun s => 1-a s/b s) p =
      areaCoefficient b (fun s => b s-a s) p := by
  have hinv := (hasFDerivAt_inv hb0).comp p hb.hasFDerivAt
  have hratio := ha.hasFDerivAt.mul hinv
  have hleft := (hasFDerivAt_const (1:ℂ) p).sub hratio
  have hright := hb.hasFDerivAt.sub ha.hasFDerivAt
  change HasFDerivAt (fun s => 1-a s*(b s)⁻¹) _ p at hleft
  change HasFDerivAt (fun s => b s-a s) _ p at hright
  have heq : (fun s => 1-a s/b s) = (fun s => 1-a s*(b s)⁻¹) := by
    funext s
    rw [div_eq_mul_inv]
  rw [heq]
  unfold areaCoefficient
  rw [hleft.fderiv, hright.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_apply, smul_eq_mul]
  have hleft0 : 1-a p*(b p)⁻¹ ≠ 0 := by
    field_simp [hb0]
    exact div_ne_zero hba hb0
  field_simp [ha0, hb0, hba, hleft0]
  <;> ring

/-- Proposition 6.2, Step 4: each square-root choice contributes q/2;
both signs together contribute q times the node area. -/
lemma square_root_choices_area (q : ℕ) (η a b c : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hη : DifferentiableAt ℂ η p) (ha : DifferentiableAt ℂ a p)
    (hb : DifferentiableAt ℂ b p) (hη0 : η p ≠ 0)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0)
    (hwrap : ∀ᶠ s in 𝓝 p, a s*b s = η s^q ∧ b s/a s = c s) :
    areaCoefficient a b p+areaCoefficient (fun s => -a s) (fun s => -b s) p =
      (q:ℂ)*areaCoefficient η c p := by
  have hc : (fun s => b s/a s) =ᶠ[𝓝 p] c := hwrap.mono fun s hs => hs.2
  have hc0 : c p ≠ 0 := by
    rw [← hc.eq_of_nhds]
    exact div_ne_zero hb0 ha0
  have hstep : areaCoefficient (fun s => a s*b s) (fun s => b s/a s) p =
      (q:ℂ)*areaCoefficient η c p := by
    calc
      _ = areaCoefficient (fun s => η s^q) c p :=
        areaCoefficient_congr _ _ _ _ p (hwrap.mono fun s hs => hs.1) hc
      _ = _ := areaCoefficient_power_left η c p hη hη0 hc0 q
  rw [areaCoefficient_both_neg a b p ha hb ha0 hb0]
  have hprod := areaCoefficient_product_ratio a b p ha hb ha0 hb0
  linear_combination hstep-hprod

end HarperSquare.ProveWalk
