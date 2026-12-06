import HarperSquare.ProveEdges.BondMotion
import HarperSquare.ProveEdges.RootMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open scoped Topology
open Matrix Module Polynomial Filter Set MeasureTheory
namespace HarperSquare.ProveEdges

lemma orderedEnergy_charpoly (f : Flux) (γ : ℝ) :
    (firstBlock f γ).charpoly = ∏ i, (X-C (orderedEnergy f γ i:ℂ)) := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (firstBlock_hermitian f γ)
  have hh := hs.charpoly_eq (by simp : finrank ℂ (EuclideanSpace ℂ (Fin f.q)) = f.q)
  have ht : (Matrix.toEuclideanLin (firstBlock f γ)).charpoly = (firstBlock f γ).charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  rw [ht] at hh
  exact hh

lemma orderedEnergy_level (f : Flux) (hq : 1 < f.q) (γ : ℝ) (i : Fin f.q) :
    (P f).eval (orderedEnergy f γ i) = 4*Real.cos γ := by
  have hz : (firstBlock f γ).charpoly.eval (orderedEnergy f γ i:ℂ) = 0 := by
    rw [orderedEnergy_charpoly, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [firstBlock_charpoly f hq γ, tiedBlock_level] at hz
  exact_mod_cast sub_eq_zero.mp hz

lemma orderedEnergy_exhaust (f : Flux) (hq : 1 < f.q) (γ E : ℝ)
    (hE : (P f).eval E = 4*Real.cos γ) : ∃ i : Fin f.q, orderedEnergy f γ i = E := by
  have hz : (firstBlock f γ).charpoly.eval (E:ℂ) = 0 := by
    rw [firstBlock_charpoly f hq γ, tiedBlock_level, hE]
    push_cast
    ring
  rw [orderedEnergy_charpoly, Polynomial.eval_prod] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hi
  exact (Complex.ofReal_inj.mp (sub_eq_zero.mp hi)).symm

lemma orderedEnergy_rootset (f : Flux) (hq : 1 < f.q) (γ : ℝ) :
    levelRoots f (Real.cos γ) = Finset.univ.image (orderedEnergy f γ) := by
  classical
  ext E
  constructor
  · intro hE
    obtain ⟨i, hi⟩ := orderedEnergy_exhaust f hq γ E ((mem_levelRoots_iff f _ E).mp hE)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  · rintro hE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    exact (mem_levelRoots_iff f _ _).mpr (orderedEnergy_level f hq γ i)

lemma orderedEnergy_injective (f : Flux) (hq : 1 < f.q) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 Real.pi) : Function.Injective (orderedEnergy f γ) := by
  classical
  have hc : (Finset.univ.image (orderedEnergy f γ)).card =
      (Finset.univ : Finset (Fin f.q)).card := by
    rw [← orderedEnergy_rootset f hq γ,
      (prop1_simple_roots f _ (cosine_mem_band γ hγ)).1]
    simp
  have hh := Finset.card_image_iff.mp hc
  exact fun i j hij => hh (Finset.mem_univ i) (Finset.mem_univ j) hij

lemma orderedEnergy_regular (f : Flux) (hq : 1 < f.q) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 Real.pi) (i : Fin f.q) :
    (P f).derivative.eval (orderedEnergy f γ i) ≠ 0 := by
  apply ((prop1_simple_roots f _ (cosine_mem_band γ hγ)).2 _ ?_).2
  exact (mem_levelRoots_iff f _ _).mpr (orderedEnergy_level f hq γ i)

lemma orderedEnergy_density (f : Flux) (hq : 1 < f.q) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 Real.pi) :
    g f (Real.cos γ) = ∑ i, (f.q:ℝ)/|(P f).derivative.eval (orderedEnergy f γ i)| := by
  classical
  rw [g, orderedEnergy_rootset f hq γ,
    Finset.sum_image (fun i _ j _ hij => orderedEnergy_injective f hq γ hγ hij)]
  rfl

lemma phase_chord_le (a b : ℝ) : ‖phase a-phase b‖ ≤ |a-b| := by
  have he : phase a = phase b*phase (a-b) := by rw [← RowProofs.phase_add]; congr 1; ring
  rw [he]
  have hf : phase b*phase (a-b)-phase b = phase b*(phase (a-b)-1) := by ring
  rw [hf, norm_mul]
  have hn : ‖phase b‖ = 1 := by simp [phase, Complex.norm_exp]
  rw [hn, one_mul, norm_sub_rev]
  have hg : phase (a-b) = Complex.exp (((2*((a-b)/2):ℝ):ℂ)*Complex.I) := by
    unfold phase
    congr 2
    push_cast
    ring
  rw [hg, AMOBackground.ChordLength.norm_one_sub_exp_double]
  calc
    2*|Real.sin ((a-b)/2)| ≤ 2*|(a-b)/2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |a-b| := by rw [abs_div]; norm_num; ring

lemma orderedEnergy_lipschitz (f : Flux) (hq : 1 < f.q) (i : Fin f.q) :
    LipschitzWith ⟨2*‖1+tiedY f‖, by positivity⟩ (fun γ => orderedEnergy f γ i) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq]
  have hs : |orderedEnergy f a i-orderedEnergy f b i| ≤
      ∑ j, |orderedEnergy f a j-orderedEnergy f b j| :=
    Finset.single_le_sum (f := fun j : Fin f.q => |orderedEnergy f a j-orderedEnergy f b j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact hs.trans ((orderedEnergy_motion f hq b a).trans
    (mul_le_mul_of_nonneg_left (phase_chord_le a b) (by positivity)))

/-- The differentiated Chambers equation in Proposition 9.5, now for
the continuous ordered eigenvalue branches. -/
lemma orderedEnergy_hasDeriv (f : Flux) (hq : 1 < f.q) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 Real.pi) (i : Fin f.q) :
    HasDerivAt (fun t => orderedEnergy f t i)
      (-4*Real.sin γ/(P f).derivative.eval (orderedEnergy f γ i)) γ := by
  apply moving_root_hasDeriv (P f) (fun t => orderedEnergy f t i) (fun t => 4*Real.cos t) γ
    (-4*Real.sin γ) (orderedEnergy_lipschitz f hq i).continuous.continuousAt
    (Eventually.of_forall (fun t => orderedEnergy_level f hq t i))
    (orderedEnergy_regular f hq γ hγ i)
  convert (Real.hasDerivAt_cos γ).const_mul (4:ℝ) using 1 <;> ring

lemma orderedEnergy_deriv_sign (f : Flux) (hq : 1 < f.q) (i : Fin f.q) :
    (∀ γ ∈ Ioo 0 Real.pi, 0 ≤ deriv (fun t => orderedEnergy f t i) γ) ∨
    (∀ γ ∈ Ioo 0 Real.pi, deriv (fun t => orderedEnergy f t i) γ ≤ 0) := by
  have href : Real.pi/2 ∈ Ioo 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hc : Continuous (fun t => (P f).derivative.eval (orderedEnergy f t i)) :=
    (P f).derivative.continuous.comp (orderedEnergy_lipschitz f hq i).continuous
  have hs := nonzero_constant_sign _ (Ioo 0 Real.pi) inferInstance hc.continuousOn
    (fun t ht => orderedEnergy_regular f hq t ht i) (Real.pi/2) href
  rcases (orderedEnergy_regular f hq (Real.pi/2) href i).lt_or_gt with hn | hp
  · left
    intro γ hγ
    rw [(orderedEnergy_hasDeriv f hq γ hγ i).deriv]
    have hden := hs.2 hn γ hγ
    exact (div_pos_of_neg_of_neg (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2]) hden).le
  · right
    intro γ hγ
    rw [(orderedEnergy_hasDeriv f hq γ hγ i).deriv]
    have hden := hs.1 hp γ hγ
    exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2]) hden.le

/-- Proposition 9.5: monotone motion on each ordered branch equates its
total variation over an interval with its endpoint displacement. -/
lemma orderedEnergy_variation (f : Flux) (hq : 1 < f.q) (i : Fin f.q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    (∫ t in a..b, |deriv (fun t => orderedEnergy f t i) t|) =
      |orderedEnergy f b i-orderedEnergy f a i| := by
  let e : ℝ → ℝ := fun t => orderedEnergy f t i
  have hac : AbsolutelyContinuousOnInterval e a b :=
    (orderedEnergy_lipschitz f hq i).lipschitzOnWith.absolutelyContinuousOnInterval
  have hnonneg : 0 ≤ ∫ t in a..b, |deriv e t| :=
    intervalIntegral.integral_nonneg_of_forall hab (fun t => abs_nonneg _)
  rcases orderedEnergy_deriv_sign f hq i with hp | hn
  · have hh : (∫ t in a..b, |deriv e t|) = e b-e a := by
      calc
        _ = ∫ t in a..b, deriv e t :=
          intervalIntegral.integral_congr_Ioo_of_le hab (fun t ht =>
            abs_of_nonneg (hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        _ = _ := hac.integral_deriv_eq_sub
    rw [hh] at hnonneg
    simpa only [e, abs_of_nonneg hnonneg] using hh
  · have hh : (∫ t in a..b, |deriv e t|) = -(e b-e a) := by
      calc
        _ = ∫ t in a..b, -deriv e t :=
          intervalIntegral.integral_congr_Ioo_of_le hab (fun t ht =>
            abs_of_nonpos (hn t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        _ = _ := by rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub]
    have hdiff : e b-e a ≤ 0 := by linarith
    simpa only [e, abs_of_nonpos hdiff] using hh

lemma density_wrap_substitution (f : Flux) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    (∫ t in a..b, Real.sin t*g f (Real.cos t)) =
      ∫ x in (Real.cos b)..Real.cos a, g f x := by
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := a) (b := b)
    (f := Real.cos) (f' := fun t => -Real.sin t) (g := g f)
    Real.continuous_cos.continuousOn (fun t _ => Real.hasDerivAt_cos t) (by
      intro t ht
      simp only [min_eq_left hab, max_eq_right hab] at ht
      have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [ht.1] : 0 ≤ t) (by linarith [ht.2] : t ≤ Real.pi)
      linarith)
  have he : (∫ t in a..b, (g f ∘ Real.cos) t * -Real.sin t) =
      -(∫ t in a..b, Real.sin t*g f (Real.cos t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    ring
  rw [he] at hh
  have hflip : (∫ x in (Real.cos a)..Real.cos b, g f x) =
      -(∫ x in (Real.cos b)..Real.cos a, g f x) :=
    intervalIntegral.integral_symm (Real.cos b) (Real.cos a)
  linarith

lemma orderedEnergy_slope_sum (f : Flux) (hq : 1 < f.q) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 Real.pi) :
    (f.q:ℝ)*(∑ i, |deriv (fun t => orderedEnergy f t i) γ|) =
      4*Real.sin γ*g f (Real.cos γ) := by
  classical
  rw [orderedEnergy_density f hq γ hγ, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(orderedEnergy_hasDeriv f hq γ hγ i).deriv, abs_div]
  have hs : |(-4:ℝ)*Real.sin γ| = 4*Real.sin γ :=
    abs_of_nonpos (by nlinarith [Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2]) |>.trans (by ring)
  rw [hs]
  ring

/-- The equality between the density-window length and q times the
summed ordered eigenvalue displacements, used before the trace estimate
in Proposition 9.5. -/
lemma density_wrap_motion (f : Flux) (hq : 1 < f.q) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    4*(∫ x in (Real.cos b)..Real.cos a, g f x) =
      (f.q:ℝ)*∑ i, |orderedEnergy f b i-orderedEnergy f a i| := by
  classical
  have hi (i : Fin f.q) : IntervalIntegrable (fun t => |deriv (fun t => orderedEnergy f t i) t|)
      volume a b :=
    ((orderedEnergy_lipschitz f hq i).lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv).abs
  calc
    _ = ∫ t in a..b, 4*Real.sin t*g f (Real.cos t) := by
      rw [← density_wrap_substitution f a b ha hab hb, ← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring
    _ = ∫ t in a..b, (f.q:ℝ)*∑ i, |deriv (fun t => orderedEnergy f t i) t| :=
      intervalIntegral.integral_congr_Ioo_of_le hab (fun t ht =>
        (orderedEnergy_slope_sum f hq t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm)
    _ = (f.q:ℝ)*∑ i, ∫ t in a..b, |deriv (fun t => orderedEnergy f t i) t| := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
        (fun i _ => hi i)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact orderedEnergy_variation f hq i a b ha hab hb

end HarperSquare.ProveEdges
