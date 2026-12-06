import HarperSquare.ProveWalk.NodeGain

/-! Proposition 6.5, Step 2: on each backward-node chart
the nonzero surviving wrap has both locally analytic square-root choices.
These are the local image paths used in finite chart subdivision. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma node_square_root_charts (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η) :
    ∃ a b : Fin (2*f.q-1) → TimePair → ℂ, ∀ j,
      AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧ a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s)) := by
  classical
  have hlocal (j : Fin (2*f.q-1)) := Preprint.local_factor_root _
    (fun s => Preprint.nodePolynomial f s.1 s.2) p η hη.2 j
  have hG0 (j : Fin (2*f.q-1)) : Preprint.axialGain f p.1 p.2 (η j p) ≠ 0 :=
    (Preprint.free_wraps f p.1 p.2 (η j p) hp.1 hp.2
      (polynomial_node_is_backward f p.1 p.2 (η j p) hp.1 hp.2 (hη.1 j).2
        (hlocal j).eq_of_nhds)).1
  choose a b hab using fun j => analytic_wrap_square_root (fun s => (η j s)^f.q)
    (fun s => Preprint.axialGain f s.1 s.2 (η j s)) p ((hη.1 j).1.pow f.q)
    (node_gain_analytic f p hp (η j) (hη.1 j).1 (hη.1 j).2)
    (pow_ne_zero _ (hη.1 j).2) (hG0 j)
  exact ⟨a,b,hab⟩


end HarperSquare.ProveWalk
