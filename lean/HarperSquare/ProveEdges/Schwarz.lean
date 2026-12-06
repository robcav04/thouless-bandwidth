import HarperSquare.Core
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped Topology
open Set Metric
namespace HarperSquare.ProveEdges

/-- The inverse of C(z) = sqrt ((1+z)/(1-z)) on the right half-plane. -/
def slitInverse (w : ℂ) : ℂ := (w^2-1)/(w^2+1)

lemma slitInverse_den (w : ℂ) (hw : 0 < w.re) : w^2+1 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  have hwi : w.im = 0 := by nlinarith
  nlinarith

lemma slitInverse_mem (w : ℂ) (hw : 0 < w.re) :
    (slitInverse w).im ≠ 0 ∨ |(slitInverse w).re| < 1 := by
  by_cases hi : (slitInverse w).im = 0
  · right
    have he : slitInverse w * (w^2+1) = w^2-1 := by
      exact (div_mul_cancel₀ _ (slitInverse_den w hw))
    have hr := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp [pow_two, hi] at hr him
    have hwi : w.im = 0 := by
      by_contra hn
      have hprod : w.im * ((slitInverse w).re-1) = 0 := by nlinarith
      have hz : (slitInverse w).re = 1 := by
        have := (mul_eq_zero.mp hprod).resolve_left hn
        linarith
      rw [hz] at hr
      nlinarith
    rw [hwi] at hr
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_pos_of_pos hw]
  · exact Or.inl hi

/-- Cayley coordinates centred at the positive point a, as in 2.3 Step 3. -/
def halfPlanePoint (a : ℝ) (t : ℂ) : ℂ := a*(1+t)/(1-t)

lemma halfPlanePoint_den (t : ℂ) (ht : ‖t‖ < 1) : 1-t ≠ 0 := by
  intro h
  have : t = 1 := (sub_eq_zero.mp h).symm
  simp [this] at ht

lemma halfPlanePoint_re (a : ℝ) (ha : 0 < a) (t : ℂ) (ht : ‖t‖ < 1) :
    0 < (halfPlanePoint a t).re := by
  have hn : 0 < Complex.normSq (1-t) :=
    Complex.normSq_pos.mpr (halfPlanePoint_den t ht)
  have ht' : t.re^2+t.im^2 < 1 := by
    have := Complex.sq_norm t
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg t]
  dsimp [halfPlanePoint]
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_mul, add_zero, sub_zero, zero_sub]
  nlinarith

lemma cayley_den (z : ℂ) (b : ℝ) (hb : 0 < b) (hz : 0 < z.re) :
    z+(b:ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma cayley_norm_le (z : ℂ) (b : ℝ) (hb : 0 < b) (hz : 0 < z.re) :
    ‖(z-(b:ℂ))/(z+(b:ℂ))‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (cayley_den z b hb hz))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    add_zero]
  nlinarith

/-- Proposition 2.3 Step 3, Schwarz's lemma in centred disk coordinates.
This is the half-plane comparison before substituting the slit map. -/
lemma halfPlane_schwarz (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F {w | 0 < w.re})
    (hp : ∀ w : ℂ, 0 < w.re → 0 < (F w).re)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hFa : F a = (b:ℂ))
    (w : ℂ) (hw : 0 < w.re) :
    ‖(F w-(b:ℂ))/(F w+(b:ℂ))‖ ≤ ‖(w-(a:ℂ))/(w+(a:ℂ))‖ := by
  let H : ℂ → ℂ := fun t =>
    (F (halfPlanePoint a t)-(b:ℂ))/(F (halfPlanePoint a t)+(b:ℂ))
  have hpoint : ∀ t ∈ ball (0:ℂ) 1, 0 < (halfPlanePoint a t).re :=
    fun t ht => halfPlanePoint_re a ha t (mem_ball_zero_iff.mp ht)
  have hdpoint : DifferentiableOn ℂ (halfPlanePoint a) (ball 0 1) := by
    intro t ht
    have hdt : DifferentiableAt ℂ (halfPlanePoint a) t := by
      unfold halfPlanePoint
      fun_prop (disch := exact halfPlanePoint_den t (mem_ball_zero_iff.mp ht))
    exact hdt.differentiableWithinAt
  have hdF : DifferentiableOn ℂ (fun t => F (halfPlanePoint a t)) (ball 0 1) :=
    hd.comp hdpoint hpoint
  have hdH : DifferentiableOn ℂ H (ball 0 1) := by
    apply DifferentiableOn.div (hdF.sub_const _) (hdF.add_const _)
    intro t ht
    exact cayley_den _ b hb (hp _ (hpoint t ht))
  have hmaps : MapsTo H (ball 0 1) (closedBall 0 1) := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr (cayley_norm_le _ b hb (hp _ (hpoint t ht)))
  have hzero : H 0 = 0 := by simp [H, halfPlanePoint, hFa]
  let t : ℂ := (w-(a:ℂ))/(w+(a:ℂ))
  have htnorm : ‖t‖ < 1 := by
    dsimp [t]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (cayley_den w a ha hw))]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      add_zero]
    nlinarith
  have hinv : halfPlanePoint a t = w := by
    have han : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    dsimp [halfPlanePoint, t]
    field_simp [cayley_den w a ha hw, han]
    ring
  have hh := Complex.norm_le_norm_of_mapsTo_ball hdH hmaps hzero htnorm
  simpa only [H, hinv, t] using hh

/-- The positive real branch of C, and the square-root cancellation in
the last paragraph of Proposition 2.3 Step 3. -/
lemma slit_real_coordinate (x : ℝ) (hx : x ∈ band) :
    let a := Real.sqrt ((1+x)/(1-x))
    0 < a ∧ a^2 = (1+x)/(1-x) ∧ slitInverse (a:ℂ) = (x:ℂ) ∧
      Real.sqrt (1-x^2) = (1-x)*a ∧ Real.sqrt (1-x^2)*a = 1+x := by
  let a := Real.sqrt ((1+x)/(1-x))
  have hm : 0 < 1-x := by linarith [hx.2]
  have hp : 0 < 1+x := by linarith [hx.1]
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hp hm)
  have ha2 : a^2 = (1+x)/(1-x) := Real.sq_sqrt (div_pos hp hm).le
  have hrel : a^2*(1-x) = 1+x := by rw [ha2]; exact div_mul_cancel₀ _ hm.ne'
  have hinv : slitInverse (a:ℂ) = (x:ℂ) := by
    unfold slitInverse
    apply (div_eq_iff (slitInverse_den (a:ℂ) ha)).mpr
    have hr : a^2-1 = x*(a^2+1) := by nlinarith
    exact_mod_cast hr
  have hsq : 0 ≤ 1-x^2 := by nlinarith [mul_pos hm hp]
  have hs : Real.sqrt (1-x^2) = (1-x)*a := by
    apply (Real.sqrt_eq_iff_eq_sq hsq (mul_pos hm ha).le).mpr
    calc
      1-x^2 = (1-x)*(1+x) := by ring
      _ = (1-x)*(a^2*(1-x)) := by rw [hrel]
      _ = ((1-x)*a)^2 := by ring
  refine ⟨ha, ha2, hinv, hs, ?_⟩
  rw [hs]
  nlinarith [hrel]

/-- Proposition 2.3 Step 3: compose with the inverse slit map, apply
Schwarz in centred disk coordinates, then cancel the square-root weights. -/
lemma slit_weighted_comparison (G : ℂ → ℂ) (h : ℝ → ℝ)
    (hd : DifferentiableOn ℂ G {z | z.im ≠ 0 ∨ |z.re| < 1})
    (hp : ∀ z : ℂ, (z.im ≠ 0 ∨ |z.re| < 1) → 0 < (G z).re)
    (hr : ∀ x ∈ band, G x = (h x:ℂ))
    (x₀ x : ℝ) (hx₀ : -1 < x₀) (horder : x₀ ≤ x) (hx : x < 1) :
    (1-x)/(1-x₀)*(Real.sqrt (1-x₀^2)*h x₀) ≤ Real.sqrt (1-x^2)*h x ∧
    Real.sqrt (1-x^2)*h x ≤ (1+x)/(1+x₀)*(Real.sqrt (1-x₀^2)*h x₀) := by
  have hb₀ : x₀ ∈ band := ⟨hx₀, lt_of_le_of_lt horder hx⟩
  have hb : x ∈ band := ⟨lt_of_lt_of_le hx₀ horder, hx⟩
  let a₀ := Real.sqrt ((1+x₀)/(1-x₀))
  let a := Real.sqrt ((1+x)/(1-x))
  obtain ⟨ha₀, ha₀2, hi₀, hw₀, hw₀a⟩ := slit_real_coordinate x₀ hb₀
  obtain ⟨ha, ha2, hi, hw, hwa⟩ := slit_real_coordinate x hb
  have hg₀ : 0 < h x₀ := by
    have hh := hp x₀ (Or.inr (abs_lt.mpr hb₀))
    simpa [hr x₀ hb₀] using hh
  have hg : 0 < h x := by
    have hh := hp x (Or.inr (abs_lt.mpr hb))
    simpa [hr x hb] using hh
  let F : ℂ → ℂ := fun w => G (slitInverse w)
  have hdF : DifferentiableOn ℂ F {w | 0 < w.re} := by
    apply hd.comp _ (fun w hw => slitInverse_mem w hw)
    intro w hw
    have hdw : DifferentiableAt ℂ slitInverse w := by
      unfold slitInverse
      fun_prop (disch := exact slitInverse_den w hw)
    exact hdw.differentiableWithinAt
  have hpF : ∀ w : ℂ, 0 < w.re → 0 < (F w).re :=
    fun w hw => hp _ (slitInverse_mem w hw)
  have hF₀ : F (a₀:ℂ) = (h x₀:ℂ) := by dsimp [F, a₀]; rw [hi₀, hr x₀ hb₀]
  have hF : F (a:ℂ) = (h x:ℂ) := by dsimp [F, a]; rw [hi, hr x hb]
  have hh := halfPlane_schwarz F hdF hpF a₀ (h x₀) ha₀ hg₀ hF₀ (a:ℂ) ha
  rw [hF] at hh
  have hratio : |(h x-h x₀)/(h x+h x₀)| ≤ |(a-a₀)/(a+a₀)| := by
    simpa only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs] using hh
  have hmon : a₀ ≤ a := by
    have hm₀ : 0 < 1-x₀ := by linarith [hb₀.2]
    have hm : 0 < 1-x := by linarith
    have hrat : (1+x₀)/(1-x₀) ≤ (1+x)/(1-x) := by
      apply (div_le_div_iff₀ hm₀ hm).mpr
      nlinarith
    rw [← ha₀2, ← ha2] at hrat
    nlinarith
  rw [abs_div, abs_of_pos (add_pos hg hg₀), abs_div,
    abs_of_nonneg (sub_nonneg.mpr hmon), abs_of_pos (add_pos ha ha₀)] at hratio
  have hcross := (div_le_div_iff₀ (add_pos hg hg₀) (add_pos ha ha₀)).mp hratio
  have hlow : a₀*h x₀ ≤ a*h x := by
    have := neg_le_abs (h x-h x₀)
    nlinarith [mul_le_mul_of_nonneg_right this (add_pos ha ha₀).le]
  have hupp : a₀*h x ≤ a*h x₀ := by
    have := le_abs_self (h x-h x₀)
    nlinarith [mul_le_mul_of_nonneg_right this (add_pos ha ha₀).le]
  constructor
  · rw [hw₀, hw]
    have hm : 1-x₀ ≠ 0 := by linarith [hb₀.2]
    have he : (1-x)/(1-x₀)*((1-x₀)*a₀*h x₀) = (1-x)*(a₀*h x₀) := by
      field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ 1-x)]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith [hb₀.1] : 0 < 1+x₀)).mpr
    calc
      (Real.sqrt (1-x^2)*h x)*(1+x₀) =
          (Real.sqrt (1-x^2)*Real.sqrt (1-x₀^2))*(a₀*h x) := by
        rw [← hw₀a]; ring
      _ ≤ (Real.sqrt (1-x^2)*Real.sqrt (1-x₀^2))*(a*h x₀) :=
        mul_le_mul_of_nonneg_left hupp (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (1+x)*(Real.sqrt (1-x₀^2)*h x₀) := by rw [← hwa]; ring

/-- The ordered-level algebra in the final paragraph of 2.3 Step 3. -/
lemma edge_comparison_consequences (H : ℝ → ℝ) (hzero : H 0 = 1)
    (hcmp : ∀ x₀ x : ℝ, -1 < x₀ → x₀ ≤ x → x < 1 →
      (1-x)/(1-x₀)*H x₀ ≤ H x ∧ H x ≤ (1+x)/(1+x₀)*H x₀) :
    MonotoneOn (fun x => H x/(1-x)) band ∧
    AntitoneOn (fun x => H x/(1+x)) band ∧
    (∀ σ b y : ℝ, (σ = -1 ∨ σ = 1) → 0 ≤ b → b ≤ y → y < 1 →
      H (σ*y) ≤ (1+y)/(1+b)*H (σ*b)) ∧
    (∀ x ∈ band, H x ≤ 1+|x|) := by
  have htip : ∀ σ b y : ℝ, (σ = -1 ∨ σ = 1) → 0 ≤ b → b ≤ y → y < 1 →
      H (σ*y) ≤ (1+y)/(1+b)*H (σ*b) := by
    intro σ b y hσ hb hby hy
    rcases hσ with rfl | rfl
    · have hh := (hcmp (-y) (-b) (by linarith) (by linarith) (by linarith)).1
      simp only [sub_neg_eq_add] at hh
      rw [div_mul_eq_mul_div] at hh ⊢
      have hc := (div_le_iff₀ (by linarith : 0 < 1+y)).mp hh
      simp only [neg_one_mul]
      apply (le_div_iff₀ (by linarith : 0 < 1+b)).mpr
      nlinarith
    · simpa only [one_mul] using (hcmp b y (by linarith) hby hy).2
  refine ⟨?_, ?_, htip, ?_⟩
  · intro x hx y hy hxy
    apply (div_le_div_iff₀ (by linarith [hx.2] : 0 < 1-x)
      (by linarith [hy.2] : 0 < 1-y)).mpr
    have hh := (hcmp x y hx.1 hxy hy.2).1
    rw [div_mul_eq_mul_div] at hh
    have := (div_le_iff₀ (by linarith [hx.2] : 0 < 1-x)).mp hh
    nlinarith
  · intro x hx y hy hxy
    apply (div_le_div_iff₀ (by linarith [hy.1] : 0 < 1+y)
      (by linarith [hx.1] : 0 < 1+x)).mpr
    have hh := (hcmp x y hx.1 hxy hy.2).2
    rw [div_mul_eq_mul_div] at hh
    have := (le_div_iff₀ (by linarith [hx.1] : 0 < 1+x)).mp hh
    nlinarith
  · intro x hx
    by_cases hx0 : 0 ≤ x
    · simpa [hzero, abs_of_nonneg hx0] using
        htip 1 0 x (Or.inr rfl) (by norm_num) hx0 hx.2
    · have hx0' : x < 0 := lt_of_not_ge hx0
      simpa [hzero, abs_of_neg hx0'] using
        htip (-1) 0 (-x) (Or.inl rfl) (by norm_num) (by linarith) (by linarith [hx.1])

end HarperSquare.ProveEdges
