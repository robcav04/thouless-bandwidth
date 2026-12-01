import HarperSquare.ProveEdges.EnergyRootCharts

noncomputable section
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

lemma continuous_finite_branches_injective {ι : Type*} [Fintype ι]
    (e : ι → ℂ → ℂ) (z : ℂ) (hc : ∀ i, ContinuousAt (e i) z)
    (hi : Function.Injective (fun i => e i z)) :
    ∀ᶠ t in 𝓝 z, Function.Injective (fun i => e i t) := by
  have hpair : ∀ i j, ∀ᶠ t in 𝓝 z, i ≠ j → e i t ≠ e j t := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    · exact ((hc i).sub (hc j)).eventually_ne (sub_ne_zero.mpr (hi.ne hij)) |>.mono
        (fun _ h _ => sub_ne_zero.mp h)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hpair i))] with t ht
  intro i j he
  by_contra hij
  exact ht i j hij he

/-- All q simple roots are enumerated by disjoint local analytic charts.
This supplies the finite root continuation used in Proposition 2.3. -/
lemma all_energy_root_charts (f : Flux) (z : ℂ) (hs : (complexLevel f z).Separable) :
    let I := {a : ℂ // a ∈ (complexLevel f z).roots.toFinset}
    ∃ e : I → ℂ → ℂ, (∀ i, AnalyticAt ℂ (e i) z ∧ e i z = i) ∧
      ∀ᶠ t in 𝓝 z, Function.Injective (fun i => e i t) ∧
        (complexLevel f t).roots.toFinset = Finset.univ.image (fun i => e i t) := by
  classical
  let I := {a : ℂ // a ∈ (complexLevel f z).roots.toFinset}
  have hd (i : I) : (complexLevel f z).derivative.eval (i:ℂ) ≠ 0 := by
    have hr : (complexLevel f z).eval (i:ℂ) = 0 :=
      (mem_roots (complexLevel_ne_zero f z)).mp (Multiset.mem_toFinset.mp i.property)
    have hh := hs.eval₂_derivative_ne_zero (RingHom.id ℂ)
      (by simpa only [eval₂_id] using hr)
    simpa only [eval₂_id] using hh
  choose e he he0 hel using (fun i : I => complexLevel_chart f z i i.property (hd i))
  refine ⟨e, fun i => ⟨he i, he0 i⟩, ?_⟩
  have hinj : ∀ᶠ t in 𝓝 z, Function.Injective (fun i => e i t) :=
    continuous_finite_branches_injective e z (fun i => (he i).continuousAt)
      (by intro i j hij; apply Subtype.ext; simpa only [he0] using hij)
  filter_upwards [hinj, eventually_all.mpr hel] with t ht hlevel
  refine ⟨ht, StopProofs.polynomial_roots_eq_image _ (complexLevel_ne_zero f t)
    (fun i => e i t) ht hlevel ?_⟩
  rw [complexLevel_degree]
  have hc := simple_roots_card (complexLevel f z) (IsAlgClosed.splits _) hs
  rw [complexLevel_degree] at hc
  simpa only [I, Fintype.card_coe] using hc.symm

end HarperSquare.ProveEdges
