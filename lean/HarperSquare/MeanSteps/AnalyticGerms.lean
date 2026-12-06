import HarperSquare.ProveWalk.LogarithmicArea
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Local analytic representatives for evaluating the rational two-form
in Proposition 6.2, Step 3. Equality is equality of analytic germs;
no dense-locus continuity argument is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.MeanSteps
abbrev Pair := ℂ × ℂ
abbrev FunctionGerm (p : Pair) := Germ (𝓝 p) ℂ

def analyticGermRing (p : Pair) : Subring (FunctionGerm p) where
  carrier := {g | ∃ f : Pair → ℂ, AnalyticAt ℂ f p ∧ (f : FunctionGerm p) = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨fun s => f s+g s, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨fun s => f s*g s, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨fun s => -f s, hf.neg, rfl⟩
abbrev AnalyticGerm (p : Pair) := ↥(analyticGermRing p)

def germ (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) : AnalyticGerm p :=
  ⟨f, f,hf,rfl⟩

lemma germ_eq (p : Pair) (f g : Pair → ℂ) (hf : AnalyticAt ℂ f p)
    (hg : AnalyticAt ℂ g p) : germ p f hf = germ p g hg ↔ f =ᶠ[𝓝 p] g := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

lemma analytic_product_zero (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : (fun s => f s*g s) =ᶠ[𝓝 p] 0) :
    f =ᶠ[𝓝 p] 0 ∨ g =ᶠ[𝓝 p] 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  by_cases hz : f =ᶠ[𝓝 p] 0
  · exact Or.inl hz
  right
  have hnon : ∃ q ∈ Metric.ball p r, f q ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hz (Filter.mem_of_superset (Metric.ball_mem_nhds p hr) hn)
  obtain ⟨q,hq,hfq⟩ := hnon
  have hnear : ∀ᶠ s in 𝓝 q, s ∈ Metric.ball p r ∧ f s ≠ 0 :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hq) ((hball hq).1.continuousAt.eventually_ne hfq)
  have hgzero : g =ᶠ[𝓝 q] 0 := by
    filter_upwards [hnear] with s hs
    exact (mul_eq_zero.mp (hball hs.1).2.2).resolve_left hs.2
  have he := (show AnalyticOnNhd ℂ g (Metric.ball p r) from
    fun s hs => (hball hs).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball p r).isPreconnected hq hgzero
  exact Filter.mem_of_superset (Metric.ball_mem_nhds p hr) (fun s hs => he hs)

instance analyticGermNoZeroDivisors (p : Pair) : NoZeroDivisors (AnalyticGerm p) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩ h
    have hh : (fun s => f s*g s) =ᶠ[𝓝 p] 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
    exact (analytic_product_zero p f g hf hg hh).imp
      (fun h => Subtype.ext (Germ.coe_eq.mpr h))
      (fun h => Subtype.ext (Germ.coe_eq.mpr h))

instance analyticGermNontrivial (p : Pair) : Nontrivial (AnalyticGerm p) := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  have he : (0:ℂ) = 1 := Germ.const_inj.mp (congrArg Subtype.val h)
  exact zero_ne_one he

instance analyticGermIsDomain (p : Pair) : IsDomain (AnalyticGerm p) :=
  NoZeroDivisors.to_isDomain _

end HarperSquare.MeanSteps


