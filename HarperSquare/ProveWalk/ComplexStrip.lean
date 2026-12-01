import HarperSquare.ProveWalk.ComplexGerms
import Mathlib.Analysis.Complex.RealDeriv

/-! Proposition 6.5, Step 2: a finite family of increasing
branches has a common holomorphic strip; the endpoint permutation
continues from the real axis to its two vertical sides. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

lemma complex_germs_eq_of_real {F G : ℂ → ℂ} (x : ℝ)
    (hF : AnalyticAt ℂ F (x:ℂ)) (hG : AnalyticAt ℂ G (x:ℂ))
    (he : (fun t : ℝ => F t) =ᶠ[𝓝 x] (fun t : ℝ => G t)) :
    F =ᶠ[𝓝 (x:ℂ)] G := by
  obtain ⟨r,hr,hFr⟩ := hF.exists_ball_analyticOnNhd
  obtain ⟨s,hs,hGs⟩ := hG.exists_ball_analyticOnNhd
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  have hball := complex_identity_of_real_germ (ball (x:ℂ) d)
    (convex_ball (x:ℂ) d).isPreconnected F G
    (hFr.mono (ball_subset_ball (min_le_left _ _)))
    (hGs.mono (ball_subset_ball (min_le_right _ _))) x (mem_ball_self hd) he
  filter_upwards [ball_mem_nhds (x:ℂ) hd] with z hz
  exact hball hz

lemma finite_complex_strip {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℂ) (hf : ∀ i x, AnalyticAt ℝ (f i) x) (a b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ι → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (F i)
        {z : ℂ | z.re ∈ Icc a b ∧ |z.im| < r}) ∧
      ∀ i (t : ℝ), F i t = f i t := by
  classical
  choose U F hU hreal hF he using fun i => exists_complex_neighborhood (f i) (hf i)
  let V : Set ℂ := ⋂ i, U i
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hVreal : ∀ t : ℝ, (t:ℂ) ∈ V := fun t => mem_iInter.mpr (fun i => hreal i t)
  obtain ⟨r,hr,hstrip⟩ := open_real_segment_strip V hV a b (fun t _ => hVreal t)
  refine ⟨r,hr,F,?_,he⟩
  intro i z hz
  exact hF i z (mem_iInter.mp (hstrip z hz.1 hz.2) i)

/-- Continuation of the permutation pairing the two vertical sides.
Only named analytic functions and the real permutation identity occur. -/
lemma complex_endpoint_permutation {ι : Type*} [Fintype ι]
    (F : ι → ℂ → ℂ) (f : ι → ℝ → ℂ) (σ : Equiv.Perm ι) (L : ℝ)
    (hF0 : ∀ i, AnalyticAt ℂ (F i) 0) (hFL : ∀ i, AnalyticAt ℂ (F i) (L:ℂ))
    (he : ∀ i (t : ℝ), F i t = f i t) (hperm : ∀ i t, f i (t+L) = f (σ i) t) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, F i (z+L) = F (σ i) z := by
  apply Filter.eventually_all.mpr
  intro i
  apply complex_germs_eq_of_real (x := 0)
  · exact (hFL i).comp_of_eq (f := fun z : ℂ => z+(L:ℂ))
      (analyticAt_id.add analyticAt_const) (by simp)
  · exact hF0 (σ i)
  · exact Filter.Eventually.of_forall (fun t => by
      change F i ((t:ℂ)+(L:ℂ)) = F (σ i) (t:ℂ)
      rw [← Complex.ofReal_add,he,he,hperm])

end HarperSquare.ProveWalk
