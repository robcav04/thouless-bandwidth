import HarperSquare.PreprintSpectral
import HarperSquare.Parity
import HarperSquare.MainSteps.ReferenceEndpoint
import Mathlib.Analysis.Normed.Group.Tannery

/-! Theorem 1.1, proof Step 1: fixed-degree convergence and
the positive-Cauchy coefficient bound imply convergence on compact subbands.
The summable geometric majorant below implements the printed Taylor-tail
argument without using the exterior fold or its moments. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.Preprint

lemma reference_taylor_even (n : ℕ) : taylor M (2*n) = (bin n)^2 := by
  rw [(reference_taylor_coefficients n).1]
  dsimp [bin]
  rw [div_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

lemma reference_taylor_bound (n : ℕ) : |taylor M n| ≤ 1 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2*m := by omega
    rw [hn, reference_taylor_even, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_self_le_mul_self (FoldProofs.bin_nonnegative m) (FoldProofs.bin_le_one m)]
  · have hn : n = 2*m+1 := by omega
    rw [hn, (reference_taylor_coefficients m).2.1]
    norm_num

lemma reference_taylor_hasSum (x : ℝ) (hx : x ∈ band) :
    HasSum (fun n : ℕ => taylor M n*x^n) (M x) := by
  have he : HasSum (fun n : ℕ => taylor M (2*n)*x^(2*n)) (M x) := by
    simpa only [reference_taylor_even] using
      FoldProofs.elliptic_return_series x (abs_lt.mpr hx)
  have ho : HasSum (fun n : ℕ => taylor M (2*n+1)*x^(2*n+1)) 0 := by
    simp only [(reference_taylor_coefficients _).2.1, zero_mul]
    exact hasSum_zero
  simpa only [add_zero] using
    HasSum.even_add_odd (f := fun n : ℕ => taylor M n*x^n) he ho

lemma density_taylor_bound (f : Flux) (n : ℕ) : |taylor (g f) n| ≤ 2 := by
  obtain ⟨Υ, _, _, _, _, _, _, hzero, hcoeff, _⟩ := cauchy_positive_response f
  by_cases hn : n = 0
  · simp [hn, hzero]
  · exact hcoeff n (by omega)

lemma density_taylor_hasSum (f : Flux) (x : ℝ) (hx : x ∈ band) :
    HasSum (fun n : ℕ => taylor (g f) n*x^n) (g f x) := by
  obtain ⟨Υ, _, _, _, _, _, _, _, _, hseries⟩ := cauchy_positive_response f
  exact hseries x hx

/-- Compact convergence, uniform in the reduced numerator. -/
theorem compact_from_taylor
    (hcoeff : ∀ n : ℕ, UniformlyTendsToZero
      (fun f => taylor (g f) n-taylor M n))
    (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ x : ℝ, |x| ≤ b → |error f x| < ε := by
  let c : Flux → ℕ → ℝ := fun f n => taylor (g f) n-taylor M n
  have hc (f : Flux) (n : ℕ) : |c f n| ≤ 4 := by
    exact (abs_sub _ _).trans (by
      have := density_taylor_bound f n
      have := reference_taylor_bound n
      linarith)
  have hgeo : Summable (fun n : ℕ => 4*b^n) :=
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hb])).mul_left 4
  let δ : Flux → ℝ := fun f => ∑' n : ℕ, |c f n| * b^n
  have hδ : UniformlyTendsToZero δ := by
    apply (uniform_zero_iff _).mpr
    have ht := tendsto_tsum_of_dominated_convergence
      (f := fun f : Flux => fun n : ℕ => |c f n| * b^n)
      (g := fun _ : ℕ => (0:ℝ)) hgeo
      (fun n => by
        simpa using (((uniform_zero_iff _).mp (hcoeff n)).abs.mul_const (b^n)))
      (Eventually.of_forall (fun f n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hb n))]
        exact mul_le_mul_of_nonneg_right (hc f n) (pow_nonneg hb n)))
    simpa only [tsum_zero] using ht
  intro ε hε
  obtain ⟨Q, hQ⟩ := hδ ε hε
  refine ⟨Q, fun f hf x hx => ?_⟩
  have hxb : x ∈ band := abs_lt.mp (hx.trans_lt hb1)
  have hs := (density_taylor_hasSum f x hxb).sub (reference_taylor_hasSum x hxb)
  have hs' : HasSum (fun n : ℕ => c f n*x^n) (error f x) := by
    simpa only [c, error, sub_mul] using hs
  have hmajor : Summable (fun n : ℕ => |c f n| * b^n) :=
    hgeo.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hb n))
      (fun n => mul_le_mul_of_nonneg_right (hc f n) (pow_nonneg hb n))
  have hdom (n : ℕ) : ‖c f n*x^n‖ ≤ |c f n| * b^n := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hx n) (abs_nonneg _)
  have hnorm : Summable (fun n : ℕ => ‖c f n*x^n‖) :=
    hmajor.of_nonneg_of_le (fun n => norm_nonneg _) hdom
  calc
    |error f x| = ‖∑' n : ℕ, c f n*x^n‖ := by rw [hs'.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖c f n*x^n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ δ f := hnorm.tsum_le_tsum hdom hmajor
    _ ≤ |δ f| := le_abs_self _
    _ < ε := hQ f hf

/-- Theorem 1.1, proof Step 2: fix one cutoff, propagate from both of
its endpoints using (2.6), and finally let the cutoff approach the tips. -/
theorem weighted_from_compact
    (hcompact : ∀ b : ℝ, 0 ≤ b → b < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
        ∀ x : ℝ, |x| ≤ b → |error f x| < ε) :
    UniformlyTendsToZero weightedError := by
  intro ε hε
  have hlim := MainSteps.reference_weighted_endpoint_dominated
  obtain ⟨δ, hδ, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε/16) (by positivity)
  let b : ℝ := 1-min (δ/2) (1/2)
  have hmpos : 0 < min (δ/2) (1/2) := lt_min (by positivity) (by norm_num)
  have hb : 0 < b := by dsimp [b]; have := min_le_right (δ/2) (1/2); linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbdist : 1-b < δ := by dsimp [b]; have := min_le_left (δ/2) (1/2); linarith
  have href (y : ℝ) (hy : b ≤ y) (hy1 : y < 1) :
      Real.sqrt (1-y^2)*M y < ε/16 := by
    have hd : dist y 1 < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have ht := hnear hy1 hd
    exact (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using ht)
  obtain ⟨Q, hQ⟩ := hcompact b hb.le hb1 (ε/16) (by positivity)
  refine ⟨Q, fun f hf => ?_⟩
  have hcut (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
      weightedHeight f (σ*b) < ε/8 := by
    have hsb : |σ*b| ≤ b := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hb]
    have he := hQ f hf (σ*b) hsb
    have hw : Real.sqrt (1-(σ*b)^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (σ*b)])
    have hm : Real.sqrt (1-(σ*b)^2)*M (σ*b) < ε/16 := by
      rcases hσ with rfl | rfl
      · simpa only [neg_one_mul, neg_sq, reference_even] using href b le_rfl hb1
      · simpa only [one_mul] using href b le_rfl hb1
    have hprod : Real.sqrt (1-(σ*b)^2)*|error f (σ*b)| < ε/16 :=
      (mul_le_of_le_one_left (abs_nonneg _) hw).trans_lt he
    dsimp [weightedHeight, error] at *
    have hl := le_abs_self (g f (σ*b)-M (σ*b))
    have hh := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (1-(σ*b)^2))
    nlinarith
  have hpoint (x : ℝ) (hx : x ∈ band) :
      |Real.sqrt (1-x^2)*error f x| ≤ ε/2 := by
    have hw : Real.sqrt (1-x^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
    by_cases hxb : |x| ≤ b
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hh := (mul_le_of_le_one_left (abs_nonneg (error f x)) hw).trans_lt (hQ f hf x hxb)
      linarith
    · have hby : b ≤ |x| := (lt_of_not_ge hxb).le
      have hy1 : |x| < 1 := abs_lt.mpr hx
      obtain ⟨σ, hσ, hxeq⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ x = σ*|x| := by
        by_cases hx0 : 0 ≤ x
        · exact ⟨1, Or.inr rfl, by simp [abs_of_nonneg hx0]⟩
        · exact ⟨-1, Or.inl rfl, by simp [abs_of_neg (lt_of_not_ge hx0)]⟩
      have hp := (edge_propagation f).2.2.2.1 σ b |x| hσ hb.le hby hy1
      have hratio : (1+|x|)/(1+b) ≤ 2 :=
        (div_le_iff₀ (by linarith : 0 < 1+b)).mpr (by linarith)
      have hnonneg : 0 ≤ weightedHeight f (σ*b) :=
        mul_nonneg (Real.sqrt_nonneg _) (density_nonnegative f _)
      have hg : weightedHeight f x < ε/4 := by
        rw [hxeq]
        exact hp.trans_lt ((mul_le_mul_of_nonneg_right hratio hnonneg).trans_lt (by
          have := hcut σ hσ
          linarith))
      have hm : Real.sqrt (1-x^2)*M x < ε/16 := by
        have hm := href |x| hby hy1
        rcases hσ with rfl | rfl
        · rw [hxeq, neg_one_mul, neg_sq, reference_even]
          simpa only [sq_abs] using hm
        · rw [hxeq, one_mul]
          simpa only [sq_abs] using hm
      have hg0 : 0 ≤ weightedHeight f x :=
        mul_nonneg (Real.sqrt_nonneg _) (density_nonnegative f _)
      have hm0 : 0 ≤ Real.sqrt (1-x^2)*M x :=
        mul_nonneg (Real.sqrt_nonneg _) (FoldProofs.reference_nonnegative x)
      have he : |Real.sqrt (1-x^2)*error f x| ≤
          weightedHeight f x+Real.sqrt (1-x^2)*M x := by
        dsimp [error, weightedHeight] at *
        rw [mul_sub]
        apply abs_le.mpr
        constructor <;> linarith [hg0, hm0]
      linarith
  have hzero : 0 ∈ {a : ℝ | ∃ x ∈ band,
      a = |Real.sqrt (1-x^2)*error f x|} := by
    refine ⟨0, by constructor <;> norm_num, ?_⟩
    simp [error, prop1_centre, FoldProofs.reference_at_zero]
  have hbdd : BddAbove {a : ℝ | ∃ x ∈ band,
      a = |Real.sqrt (1-x^2)*error f x|} := by
    refine ⟨ε/2, ?_⟩
    rintro a ⟨x, hx, rfl⟩
    exact hpoint x hx
  have hn : 0 ≤ weightedError f := le_csSup hbdd hzero
  rw [abs_of_nonneg hn]
  have hsup : weightedError f ≤ ε/2 := by
    apply csSup_le
    · exact ⟨0, hzero⟩
    · rintro a ⟨x, hx, rfl⟩
      exact hpoint x hx
  linarith

end HarperSquare.Preprint
