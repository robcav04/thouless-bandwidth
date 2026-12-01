import HarperSquare.ExampleProofs.SineIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace HarperSquare.ExampleProofs

/-- A global lift of the argument of cos ψ + i a sin ψ, with no branch cut. -/
def scaledAngle (a ψ : ℝ) : ℝ := ψ + Real.arctan
  ((a-1)*Real.sin ψ*Real.cos ψ/(Real.cos ψ^2+a*Real.sin ψ^2))

theorem scaledAngle_sin_cos (a ψ : ℝ) (ha : 0 < a) :
    Real.cos (scaledAngle a ψ) = Real.cos ψ /
      Real.sqrt (Real.cos ψ^2+a^2*Real.sin ψ^2) ∧
    Real.sin (scaledAngle a ψ) = a*Real.sin ψ /
      Real.sqrt (Real.cos ψ^2+a^2*Real.sin ψ^2) := by
  let c := Real.cos ψ
  let s := Real.sin ψ
  let P := c^2+a*s^2
  let B := (a-1)*s*c
  let Q := c^2+a^2*s^2
  have hu : c^2+s^2=1 := by dsimp [c,s]; nlinarith [Real.sin_sq_add_cos_sq ψ]
  have hp : 0 < P := by simpa [P,c,s] using trig_form_positive 1 a ψ (by norm_num) ha
  have hq : 0 < Q := by simpa [Q,c,s] using trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)
  have hpq : P^2+B^2=Q := by
    calc
      _ = Q*(c^2+s^2) := by dsimp [P,B,Q]; ring
      _ = Q := by rw [hu,mul_one]
  have hfrac : 1+(B/P)^2=Q/P^2 := by
    field_simp [hp.ne']
    nlinarith [hpq]
  have hsqrt : Real.sqrt (1+(B/P)^2)=Real.sqrt Q/P := by
    rw [hfrac,Real.sqrt_div hq.le,Real.sqrt_sq hp.le]
  change Real.cos (ψ+Real.arctan (B/P))=c/Real.sqrt Q ∧
    Real.sin (ψ+Real.arctan (B/P))=a*s/Real.sqrt Q
  rw [Real.cos_add,Real.sin_add,Real.cos_arctan,Real.sin_arctan,hsqrt]
  change c*(1/(Real.sqrt Q/P))-s*((B/P)/(Real.sqrt Q/P))=c/Real.sqrt Q ∧
    s*(1/(Real.sqrt Q/P))+c*((B/P)/(Real.sqrt Q/P))=a*s/Real.sqrt Q
  constructor <;> field_simp [hp.ne',(Real.sqrt_pos.mpr hq).ne']
  · dsimp [P,B]
    nlinarith [congrArg (fun t : ℝ => c*t) hu]
  · dsimp [P,B]
    nlinarith [congrArg (fun t : ℝ => a*s*t) hu]

theorem scaledAngle_deriv (a ψ : ℝ) (ha : 0 < a) :
    HasDerivAt (scaledAngle a)
      (a/(Real.cos ψ^2+a^2*Real.sin ψ^2)) ψ := by
  let P : ℝ → ℝ := fun v => Real.cos v^2+a*Real.sin v^2
  let B : ℝ → ℝ := fun v => (a-1)*Real.sin v*Real.cos v
  let Q := Real.cos ψ^2+a^2*Real.sin ψ^2
  have hp : 0 < P ψ := by simpa [P] using trig_form_positive 1 a ψ (by norm_num) ha
  have hq : 0 < Q := by simpa [Q] using trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)
  have hP : HasDerivAt P (2*B ψ) ψ := by
    convert ((Real.hasDerivAt_cos ψ).pow 2).add
      (((Real.hasDerivAt_sin ψ).pow 2).const_mul a) using 1 <;>
      (try dsimp [P,B]) <;> ring
  have hB : HasDerivAt B ((a-1)*(Real.cos ψ^2-Real.sin ψ^2)) ψ := by
    convert ((Real.hasDerivAt_sin ψ).const_mul (a-1)).mul
      (Real.hasDerivAt_cos ψ) using 1 <;> (try dsimp [B]) <;> ring
  have hu := Real.sin_sq_add_cos_sq ψ
  have hpq : P ψ^2+B ψ^2=Q := by
    calc
      _ = Q*(Real.sin ψ^2+Real.cos ψ^2) := by dsimp [P,B,Q]; ring
      _ = Q := by rw [hu,mul_one]
  have hN : P ψ^2-B ψ^2+(a-1)*(Real.cos ψ^2-Real.sin ψ^2)*P ψ=a := by
    calc
      _ = a*(Real.sin ψ^2+Real.cos ψ^2)^2 := by dsimp [P,B]; ring
      _ = a := by rw [hu]; ring
  have hfrac : 1+(B ψ/P ψ)^2=Q/P ψ^2 := by
    field_simp [hp.ne']
    nlinarith [hpq]
  have hh := (hasDerivAt_id ψ).add ((hB.div hP hp.ne').arctan)
  convert hh using 1
  · funext v
    rfl
  · simp only [one_div,Pi.div_apply]
    change a/Q = 1+(1+(B ψ/P ψ)^2)⁻¹*
      ((((a-1)*(Real.cos ψ^2-Real.sin ψ^2))*P ψ-B ψ*(2*B ψ))/P ψ^2)
    rw [hfrac]
    field_simp [hp.ne',hq.ne']
    nlinarith [congrArg (fun t : ℝ => P ψ^2*t) hpq,
      congrArg (fun t : ℝ => P ψ^2*t) hN]

theorem scaledAngle_zero (a : ℝ) : scaledAngle a 0=0 := by simp [scaledAngle]

theorem scaledAngle_pi (a : ℝ) : scaledAngle a Real.pi=Real.pi := by simp [scaledAngle]

theorem scaledAngle_half_pi (a : ℝ) : scaledAngle a (Real.pi/2)=Real.pi/2 := by
  simp [scaledAngle]

theorem scaledAngle_add_pi (a ψ : ℝ) :
    scaledAngle a (ψ+Real.pi)=scaledAngle a ψ+Real.pi := by
  simp [scaledAngle,Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem scaledAngle_tan (a ψ : ℝ) (ha : 0 < a) :
    Real.tan (scaledAngle a ψ)=a*Real.tan ψ := by
  obtain ⟨hc,hs⟩ := scaledAngle_sin_cos a ψ ha
  rw [Real.tan_eq_sin_div_cos,hc,hs,Real.tan_eq_sin_div_cos]
  have hq : 0 < Real.cos ψ^2+a^2*Real.sin ψ^2 :=
    by simpa using trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)
  by_cases hcos : Real.cos ψ=0
  · simp [hcos]
  · field_simp [hcos,(Real.sqrt_pos.mpr hq).ne']

theorem scaledAngle_strictMono (a : ℝ) (ha : 0 < a) : StrictMono (scaledAngle a) :=
  strictMono_of_hasDerivAt_pos (fun ψ => scaledAngle_deriv a ψ ha) (fun ψ =>
    div_pos ha (by simpa using trig_form_positive 1 (a^2) ψ (by norm_num) (sq_pos_of_pos ha)))

open Set Filter
set_option maxHeartbeats 800000 in
theorem ellipse_phase_increasing (x : ℝ) (hx : |x|<1)
    (p q θ : ℝ→ℝ) (hθ : Differentiable ℝ θ)
    (hp : ∀ k, 0<p k) (hq : ∀ k, 0<q k)
    (hp2 : ∀ k, p k^2=1-x*Real.sin (k/2)^2)
    (hq2 : ∀ k, q k^2=1+x*Real.cos (k/2)^2)
    (hpD : ∀ k, HasDerivAt p (-x*Real.sin (k/2)*Real.cos (k/2)/(2*p k)) k)
    (hqD : ∀ k, HasDerivAt q (-x*Real.sin (k/2)*Real.cos (k/2)/(2*q k)) k)
    (hcs : ∀ k, Real.cos (θ k)=-q k*Real.sin (k/2) ∧
      Real.sin (θ k)=p k*Real.cos (k/2)) : StrictMono θ := by
  apply strictMono_of_deriv_pos
  intro k
  let s := Real.sin (k/2)
  let c := Real.cos (k/2)
  have hlin : HasDerivAt (fun t : ℝ => t/2) (1/2) k := by simpa using (hasDerivAt_id k).div_const 2
  have hs := (Real.hasDerivAt_sin (k/2)).comp k hlin
  have hc := (Real.hasDerivAt_cos (k/2)).comp k hlin
  have hA := ((hqD k).neg.mul hs).congr_of_eventuallyEq (Eventually.of_forall fun t => (hcs t).1)
  have hB := ((hpD k).mul hc).congr_of_eventuallyEq (Eventually.of_forall fun t => (hcs t).2)
  have hAc := ((Real.hasDerivAt_cos (θ k)).comp k (hθ k).hasDerivAt).unique hA
  have hBc := ((Real.hasDerivAt_sin (θ k)).comp k (hθ k).hasDerivAt).unique hB
  have hd : deriv θ k=Real.cos (θ k)*
      ((-x*s*c/(2*p k))*c+p k*(-s/2))-
      Real.sin (θ k)*((x*s*c/(2*q k))*s-q k*(c/2)) := by
    dsimp only [Function.comp_apply,Pi.neg_apply] at hAc hBc
    dsimp [s,c]
    linear_combination Real.cos (θ k)*hBc-Real.sin (θ k)*hAc+
      -deriv θ k*(Real.sin_sq_add_cos_sq (θ k))
  have hunit : s^2+c^2=1 := Real.sin_sq_add_cos_sq (k/2)
  have hnum : deriv θ k=(1+x*(c^2-s^2))/(2*p k*q k) := by
    rw [hd,(hcs k).1,(hcs k).2]
    change (-q k*s)*((-x*s*c/(2*p k))*c+p k*(-s/2))-
      (p k*c)*((x*s*c/(2*q k))*s-q k*(c/2))=(1+x*(c^2-s^2))/(2*p k*q k)
    field_simp [(hp k).ne',(hq k).ne']
    rw [hp2 k,hq2 k]
    change _= _
    dsimp only [s,c] at hunit ⊢
    linear_combination (x^2*Real.sin (k/2)^2*Real.cos (k/2)^2+
      (1-x*Real.sin (k/2)^2)*(1+x*Real.cos (k/2)^2))*hunit
  rw [hnum]
  apply div_pos ?_ (mul_pos (mul_pos (by norm_num) (hp k)) (hq k))
  have hbound : |c^2-s^2|≤1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg s,sq_nonneg c]
  have hab : |x*(c^2-s^2)|<1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg x)).trans_lt (by simpa using hx)
  linarith [abs_lt.mp hab |>.1]

end HarperSquare.ExampleProofs
