import HarperSquare.ProveFlow.LocalExistence

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

variable {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Lift an ambient solution through a reconstruction map, once preservation
of the compactified level has been verified. This only packages the local
chart step in Proposition 7.2, Step 3. -/
theorem lift_reconstructed_local_solution (K U : Set A) (W : Set E)
    (c : A → E) (R : E → A) (V : E → E)
    (hcR : ∀ q ∈ W, c (R q) = q) (hRU : ∀ q ∈ W, R q ∈ U)
    (p : K) (hp : p.val ∈ U) (hRc : R (c p.val) = p.val)
    (α : ℂ → E) (hα0 : α 0 = c p.val)
    (hα : ∀ᶠ t in 𝓝 (0:ℂ), α t ∈ W ∧ HasDerivAt α (V (α t)) t)
    (hmem : ∀ᶠ t in 𝓝 (0:ℂ), R (α t) ∈ K) :
    ∃ a : ℂ → K, a 0 = p ∧ ∀ᶠ t in 𝓝 (0:ℂ),
      (a t).val ∈ U ∧ HasDerivAt (fun s => c (a s).val) (V (c (a t).val)) t := by
  classical
  let a : ℂ → K := fun t => if ht : R (α t) ∈ K then ⟨R (α t),ht⟩ else p
  have h0 : R (α 0) = p.val := by rw [hα0,hRc]
  have hm0 : R (α 0) ∈ K := by rw [h0]; exact p.property
  have ha0 : a 0 = p := by apply Subtype.ext; simp only [a,dite_eq_left hm0,h0]
  have hval : (fun t => (a t).val) =ᶠ[𝓝 (0:ℂ)] (fun t => R (α t)) := by
    filter_upwards [hmem] with t ht
    simp only [a,dite_eq_left ht]
  have hc : (fun t => c (a t).val) =ᶠ[𝓝 (0:ℂ)] α := by
    filter_upwards [hval,hα] with t ht hαt
    rw [ht,hcR _ hαt.1]
  refine ⟨a,ha0,?_⟩
  filter_upwards [hval,hα,hc,hc.eventually_nhds] with t ht hαt hct hctN
  refine ⟨by rw [ht]; exact hRU _ hαt.1,?_⟩
  rw [hct]
  exact hαt.2.congr_of_eventuallyEq hctN

end HarperSquare.ProveFlow
