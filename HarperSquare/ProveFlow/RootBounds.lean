import HarperSquare.ProveFlow.Sphere
import HarperSquare.ProveFlow.RootFactorization
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Bases

noncomputable section
open Set Filter Finset Polynomial Metric Bornology
open scoped Topology
namespace HarperSquare.ProveFlow

instance sphere_firstCountable : FirstCountableTopology (OnePoint ℂ) where
  nhds_generated_countable p := by
    cases p using OnePoint.rec with
    | coe z => rw [OnePoint.nhds_coe_eq]; infer_instance
    | infty =>
      rw [OnePoint.nhds_infty_eq,coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact, ← Metric.comap_dist_right_atTop (0:ℂ)]
      infer_instance

/-- Proposition 7.2, Step 1: the elementary uniform bound for roots of a
monic polynomial with bounded coefficients. -/
theorem monic_root_norm_bound (p : Polynomial ℂ) (hp : p.Monic) (N : ℕ)
    (hN : p.natDegree ≤ N) (z : ℂ) (hz : p.IsRoot z) :
    ‖z‖ ≤ (∑ i ∈ Finset.range (N+1), ‖p.coeff i‖)+1 := by
  have hsup : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ Finset.range (N+1), ‖p.coeff i‖₊ := by
    apply Finset.sup_le
    intro i hi
    apply Finset.single_le_sum (f := fun j => ‖p.coeff j‖₊) (fun j _ => by positivity) (Finset.mem_range.mpr ?_)
    have := Finset.mem_range.mp hi
    omega
  have hb := hz.norm_lt_cauchyBound hp.ne_zero
  simp only [Polynomial.cauchyBound,hp.leadingCoeff,nnnorm_one,div_one] at hb
  have hle : ‖z‖₊ ≤ (∑ i ∈ Finset.range (N+1), ‖p.coeff i‖₊)+1 := hb.le.trans (by gcongr)
  have hr := (NNReal.coe_le_coe).mpr hle
  simpa using hr

theorem monic_roots_eventually_bounded {α : Type*} {l : Filter α}
    (p : α → Polynomial ℂ) (N : ℕ) (c : ℕ → ℂ)
    (hmonic : ∀ᶠ a in l, (p a).Monic)
    (hdeg : ∀ᶠ a in l, (p a).natDegree ≤ N)
    (hcoeff : ∀ i ≤ N, Tendsto (fun a => (p a).coeff i) l (𝓝 (c i))) :
    ∃ B : ℝ, ∀ᶠ a in l, ∀ z, (p a).IsRoot z → ‖z‖ ≤ B := by
  let B := (∑ i ∈ Finset.range (N+1), ‖c i‖)+2
  have hs : Tendsto (fun a => ∑ i ∈ Finset.range (N+1), ‖(p a).coeff i‖) l
      (𝓝 (∑ i ∈ Finset.range (N+1), ‖c i‖)) := by
    apply tendsto_finset_sum
    intro i hi
    exact (hcoeff i (by have := Finset.mem_range.mp hi; omega)).norm
  refine ⟨B,?_⟩
  filter_upwards [hmonic,hdeg,hs.eventually (eventually_lt_nhds (show
    (∑ i ∈ Finset.range (N+1), ‖c i‖) < B-1 by dsimp [B]; linarith))] with a ha hd hb
  intro z hz
  have := monic_root_norm_bound (p a) ha N hd z hz
  linarith

end HarperSquare.ProveFlow
