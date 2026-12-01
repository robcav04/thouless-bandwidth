import HarperSquare.ProveWalk.SquareTime

/-! Proposition 6.5, Step 1: every node and each actual
square-root chart has the same level, as supplied by Proposition 6.1. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma polynomial_node_is_backward (f : Flux) (u z η : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0)
    (hroot : (Preprint.nodePolynomial f u z).eval η = 0) : Preprint.backwardNode f u z η := by
  have hφ : ∀ j, j < f.q → omega f^j ≠ 0 := fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := Preprint.axial_degrees (fun j => omega f^j)
    f.q f.q_pos hφ (by simp)
  have he := ((hd (u*z) (z/u) (mul_ne_zero hu hz) (div_ne_zero hz hu)).2.2.2.2.2.2 η hη).1
  change (Preprint.nodePolynomial f u z).eval η =
    (u*z)*η^(f.q-1)/(z/u)*(Preprint.axialTransfer f u z η) 0 1 at he
  have hc : (u*z)*η^(f.q-1)/(z/u) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hu hz) (pow_ne_zero _ hη)) (div_ne_zero hz hu)
  rw [hroot] at he
  exact ⟨hη,(mul_eq_zero.mp he.symm).resolve_left hc⟩

lemma node_wrap_level_point (f : Flux) (u z η a b : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0)
    (hroot : (Preprint.nodePolynomial f u z).eval η = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a*b = η^f.q)
    (hratio : b/a = Preprint.axialGain f u z η) : squareLevel (a,b) = D f u z/4 := by
  have hnode := polynomial_node_is_backward f u z η hu hz hη hroot
  have hd := (Preprint.free_wraps f u z η hu hz hnode).2.1
  rw [_root_.zpow_neg,zpow_natCast] at hd
  simp only [← hab,← hratio] at hd
  rw [hd]
  unfold squareLevel hop
  field_simp [ha,hb]
  <;> ring

lemma squareLevel_both_neg (a b : ℂ) : squareLevel (-a,-b) = squareLevel (a,b) := by
  unfold squareLevel hop
  simp only [inv_neg]
  ring

lemma node_wrap_level_eventual (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s))) (j : Fin (2*f.q-1)) :
    (fun s => squareLevel (a j s,b j s)) =ᶠ[𝓝 p] (fun s => D f s.1 s.2/4) := by
  have hr := Preprint.local_factor_root _ (fun s => Preprint.nodePolynomial f s.1 s.2)
    p η hη.2 j
  filter_upwards [hr,(hab j).2.2.2.2,
    continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2,
    (hη.1 j).1.continuousAt.eventually_ne (hη.1 j).2,
    (hab j).1.continuousAt.eventually_ne (hab j).2.2.1,
    (hab j).2.1.continuousAt.eventually_ne (hab j).2.2.2.1] with s hs hw hs1 hs2 hsη hsa hsb
  exact node_wrap_level_point f s.1 s.2 (η j s) (a j s) (b j s)
    hs1 hs2 hsη hs hsa hsb hw.1 hw.2

end HarperSquare.ProveWalk
