import HarperSquare.ProveWalk.Complexify
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! Proposition 6.5, Step 2: glue the local holomorphic
extensions along the real axis. Their agreement follows from the identity
principle on intersecting balls with real centers. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

structure ComplexExtension (f : ℝ → ℂ) (x : ℝ) where
  fn : ℂ → ℂ
  radius : ℝ
  positive : 0 < radius
  analytic : AnalyticOnNhd ℂ fn (ball (x:ℂ) radius)
  agrees : ∀ t ∈ ball x radius, fn t = f t

lemma exists_complexExtension (f : ℝ → ℂ) (x : ℝ) (hf : AnalyticAt ℝ f x) :
    Nonempty (ComplexExtension f x) := by
  obtain ⟨F,hF,he⟩ := analyticAt_complex_extension f x hf
  obtain ⟨r,hr,hFr⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨s,hs,hFs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨⟨F,min r s,lt_min hr hs,hFr.mono (ball_subset_ball (min_le_left _ _)),?_⟩⟩
  intro t ht
  exact hFs (ball_subset_ball (min_le_right _ _) ht)

lemma ofReal_tendsto_punctured (x : ℝ) :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun he => ht (Complex.ofReal_injective he)

lemma complex_identity_of_real_germ (U : Set ℂ) (hU : IsPreconnected U)
    (F G : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (x : ℝ) (hx : (x:ℂ) ∈ U)
    (he : (fun t : ℝ => F t) =ᶠ[𝓝 x] (fun t => G t)) : EqOn F G U := by
  apply hF.eqOn_of_preconnected_of_frequently_eq hG hU hx
  exact (ofReal_tendsto_punctured x).frequently
    ((he.filter_mono nhdsWithin_le_nhds).frequently)

lemma ComplexExtension.overlap {f : ℝ → ℂ} {x y : ℝ}
    (A : ComplexExtension f x) (B : ComplexExtension f y) :
    EqOn A.fn B.fn (ball (x:ℂ) A.radius ∩ ball (y:ℂ) B.radius) := by
  intro z hz
  let U := ball (x:ℂ) A.radius ∩ ball (y:ℂ) B.radius
  have hre : ∀ (a : ℝ) (r : ℝ), z ∈ ball (a:ℂ) r → z.re ∈ ball a r := by
    intro a r ha
    rw [mem_ball,Real.dist_eq]
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm (z-(a:ℂ))).trans_lt (by
        simpa only [mem_ball,dist_eq_norm] using ha)
  have hxr := hre x A.radius hz.1
  have hyr := hre y B.radius hz.2
  have hc : (z.re:ℂ) ∈ U := by
    constructor
    · simpa only [mem_ball,Complex.isometry_ofReal.dist_eq] using hxr
    · simpa only [mem_ball,Complex.isometry_ofReal.dist_eq] using hyr
  have hn : ball x A.radius ∩ ball y B.radius ∈ 𝓝 z.re :=
    inter_mem (isOpen_ball.mem_nhds hxr) (isOpen_ball.mem_nhds hyr)
  have he : (fun t : ℝ => A.fn t) =ᶠ[𝓝 z.re] (fun t => B.fn t) := by
    filter_upwards [hn] with t ht
    exact (A.agrees t ht.1).trans (B.agrees t ht.2).symm
  have heq := complex_identity_of_real_germ U
    ((convex_ball (x:ℂ) A.radius).inter (convex_ball (y:ℂ) B.radius)).isPreconnected
    A.fn B.fn (A.analytic.mono inter_subset_left) (B.analytic.mono inter_subset_right)
    z.re hc he
  exact heq hz

lemma exists_complex_neighborhood (f : ℝ → ℂ) (hf : ∀ x, AnalyticAt ℝ f x) :
    ∃ U : Set ℂ, ∃ F : ℂ → ℂ, IsOpen U ∧ (∀ t : ℝ, (t:ℂ) ∈ U) ∧
      AnalyticOnNhd ℂ F U ∧ ∀ t : ℝ, F t = f t := by
  classical
  let A : (x : ℝ) → ComplexExtension f x := fun x =>
    Classical.choice (exists_complexExtension f x (hf x))
  let U : Set ℂ := ⋃ x : ℝ, ball (x:ℂ) (A x).radius
  let F : ℂ → ℂ := fun z => if hz : z ∈ U then
    (A (Classical.choose (mem_iUnion.mp hz))).fn z else 0
  have hreal : ∀ t : ℝ, (t:ℂ) ∈ U := fun t =>
    mem_iUnion.mpr ⟨t,mem_ball_self (A t).positive⟩
  have he : ∀ (x : ℝ) (z : ℂ), z ∈ ball (x:ℂ) (A x).radius → F z = (A x).fn z := by
    intro x z hz
    have hzU : z ∈ U := mem_iUnion.mpr ⟨x,hz⟩
    simp only [F,dite_eq_left hzU]
    exact (A (Classical.choose (mem_iUnion.mp hzU))).overlap (A x)
      ⟨Classical.choose_spec (mem_iUnion.mp hzU),hz⟩
  refine ⟨U,F,isOpen_iUnion (fun _ => isOpen_ball),hreal,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    apply ((A x).analytic z hx).congr
    filter_upwards [isOpen_ball.mem_nhds hx] with w hw
    exact (he x w hw).symm
  · intro t
    exact (he t t (mem_ball_self (A t).positive)).trans
      ((A t).agrees t (mem_ball_self (A t).positive))

/-- Compactness supplies one common complex strip over the momentum turn. -/
lemma open_real_segment_strip (U : Set ℂ) (hU : IsOpen U) (a b : ℝ)
    (hreal : ∀ t ∈ Icc a b, (t:ℂ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, z.re ∈ Icc a b → |z.im| < r → z ∈ U := by
  let K : Set ℂ := (fun t : ℝ => (t:ℂ)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by rintro z ⟨t,ht,rfl⟩; exact hreal t ht
  obtain ⟨r,hr,hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r,hr,?_⟩
  intro z hrez him
  apply hsub
  apply mem_thickening_iff.mpr
  refine ⟨(z.re:ℂ),⟨z.re,hrez,rfl⟩,?_⟩
  simpa [dist_eq_norm,Complex.norm_def,Complex.normSq_apply,← pow_two,
    Real.sqrt_sq_eq_abs] using him

end HarperSquare.ProveWalk
