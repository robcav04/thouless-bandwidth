import HarperSquare.StopProofs.ClockPresheaf
import Mathlib.Data.Fintype.EquivFin

/-! §3.2: continue the positive germs after the running pointwise
count has been obtained by derivative alternation. No stopped count enters. -/
noncomputable section
open scoped Topology
open Filter Set TopologicalSpace CategoryTheory
namespace HarperSquare.WalkSteps

lemma positive_family_at {ι : Type*} [Fintype ι] (f : Flux) (t a : ℝ)
    (hlocal : ∀ x : ℝ, ∃ U : Opens ℝ, x∈U ∧ _root_.IsPreconnected (U : Set ℝ) ∧
      ∀ y (hy : y∈U), Function.Surjective ((StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ U y hy))
    (Z : ι → ℝ → ℂ) (V : ι → ℝ → ℝ)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) a) (hV : ∀ i, AnalyticAt ℝ (V i) a)
    (hr : ∀ i, ∀ᶠ k in 𝓝 a, (tiedTick f k t).charpoly.eval (Z i k)=0)
    (hs : ∀ i, ∀ᶠ k in 𝓝 a, Real.sin k≠0 → V i k=elapsedSlope f k (Z i k))
    (he : ∀ᶠ k in 𝓝[≠] a, ∀ z∈tickRoots f k t, ∃ i, z=Z i k)
    (hi : Function.Injective (fun i => Z i a))
    (hc : Fintype.card {i : ι // 0<V i a}=f.q) :
    ∃ S : Fin f.q → StopProofs.BranchSection (StopProofs.clockAdmissible f t) ⊤,
      ∀ x : ℝ, Function.Bijective (fun j =>
        (StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ ⊤ x (by trivial) (S j)) := by
  classical
  let P := StopProofs.clockAdmissible f t
  let J := {i : ι // 0<V i a}
  have hsection (i : J) := StopProofs.clock_section_exists f t a (Z i.val) (V i.val)
    (hZ i.val) (hV i.val) i.property (hr i.val) (hs i.val)
  choose U hU s hmatch using hsection
  let g : J → ToType ((StopProofs.branchPresheaf P).stalk a) :=
    fun i => (StopProofs.branchPresheaf P).germ (U i) a (hU i) (s i)
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      have hm := StopProofs.branch_germ_eventuallyEq P a (hU i) (hU j) (s i) (s j) hij
      have heq : Z i.val a=Z j.val a := by
        have h := hm.self_of_nhds
        rw [(hmatch i).self_of_nhds,(hmatch j).self_of_nhds] at h
        exact congrArg Prod.fst h
      exact Subtype.ext (hi heq)
    · intro b
      obtain ⟨W,hW,r,i,hrb,hri,hpi⟩ := StopProofs.clock_germ_matches_at f t a Z V hZ hV hs he b
      let j : J := ⟨i,hpi⟩
      refine ⟨j,?_⟩
      have hm : (s j).val=ᶠ[𝓝 a] r.val := by
        filter_upwards [hmatch j,hri] with k hj hr
        exact hj.trans hr.symm
      exact (StopProofs.branch_germ_eq_of_eventuallyEq P a (hU j) hW (s j) r hm).trans hrb
  let e : J ≃ Fin f.q := Fintype.equivFinOfCardEq hc
  let A : Fin f.q → ToType ((StopProofs.branchPresheaf P).stalk a) := fun i => g (e.symm i)
  have hA : Function.Bijective A := hg.comp e.symm.bijective
  choose S hS using (fun i => StopProofs.branch_extension P hlocal a (A i))
  refine ⟨S,?_⟩
  intro x
  constructor
  · intro i j hij
    have heq : S i=S j := StopProofs.branch_germ_injective P ⊤ isPreconnected_univ x (by trivial) hij
    apply hA.injective
    rw [← hS i,← hS j,heq]
  · intro b
    obtain ⟨T,hT⟩ := StopProofs.branch_extension P hlocal x b
    obtain ⟨i,hi⟩ := hA.surjective ((StopProofs.branchPresheaf P).germ ⊤ a (by trivial) T)
    have heq : S i=T := StopProofs.branch_germ_injective P ⊤ isPreconnected_univ a (by trivial)
      ((hS i).trans hi)
    exact ⟨i,(congrArg (fun s : StopProofs.BranchSection P ⊤ =>
      (StopProofs.branchPresheaf P).germ ⊤ x (by trivial) s) heq).trans hT⟩

end HarperSquare.WalkSteps
