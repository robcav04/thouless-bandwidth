import HarperSquare.Core
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.StopProofs

lemma eventually_injective_branches {ι : Type*} [Fintype ι]
    (z : ι → ℝ → ℂ) (d : ι → ℂ) (a : ℝ)
    (hd : ∀ i, HasDerivAt (z i) (d i) a)
    (hinj : Function.Injective (fun i => (z i a, d i))) :
    ∀ᶠ k in 𝓝[≠] a, Function.Injective (fun i => z i k) := by
  have hp : ∀ i j, i≠j → ∀ᶠ k in 𝓝[≠] a, z i k≠z j k := by
    intro i j hij
    by_cases hval : z i a=z j a
    · have hder : d i-d j≠0 := by
        intro he
        apply hij
        apply hinj
        exact Prod.ext hval (sub_eq_zero.mp he)
      have h := ((hd i).sub (hd j)).eventually_ne (c := (0:ℂ)) hder
      filter_upwards [h] with k hk
      exact sub_ne_zero.mp hk
    · have h := ((hd i).continuousAt.sub (hd j).continuousAt).eventually_ne (sub_ne_zero.mpr hval)
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with k hk
      exact sub_ne_zero.mp hk
  have hfin := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    show ∀ᶠ k in 𝓝[≠] a, i≠j → z i k≠z j k from
      by
        by_cases h : i=j
        · simp [h]
        · exact (hp i j h).mono (fun _ hk _ => hk)))
  filter_upwards [hfin] with k hk
  intro i j heq
  by_contra hij
  exact hk i j hij heq

lemma polynomial_roots_eq_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℂ[X]) (hp : p≠0) (z : ι → ℂ) (hz : Function.Injective z)
    (hr : ∀ i, p.eval (z i)=0) (hc : p.natDegree=Fintype.card ι) :
    p.roots.toFinset=Finset.univ.image z := by
  classical
  have hsub : Finset.univ.image z ⊆ p.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i,hi,rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hr i))
  have hle : p.roots.toFinset.card ≤ (Finset.univ.image z).card := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, ← hc]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

end HarperSquare.StopProofs
