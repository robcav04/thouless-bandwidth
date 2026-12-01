import HarperSquare.ProveEdges.ExteriorDecay

noncomputable section
open scoped Topology
open Polynomial Filter Asymptotics MeasureTheory Set Bornology
namespace HarperSquare.EdgeSteps
open ProveEdges

/-- Leading-degree polynomial growth, keeping the degree instead of
discarding it after showing it is at least two. -/
lemma polynomial_inverse_degree_decay (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ w : ℂ, B ≤ ‖w‖ →
      ‖(p.eval w)⁻¹‖ ≤ C/‖w‖^p.natDegree := by
  have hdeg : (X^p.natDegree : ℂ[X]).degree ≤ p.degree := by
    rw [degree_X_pow,degree_eq_natDegree hp]
  have ho := (Polynomial.isBigO_cobounded_of_degree_le hdeg).inv_rev
    ((eventually_cobounded_le_norm (E := ℂ) 1).mono (fun w hw hz => by
      have hn : w ≠ 0 := by intro h; simp [h] at hw; norm_num at hw
      simp only [eval_pow,eval_X] at hz
      exact (pow_ne_zero _ hn hz).elim))
  obtain ⟨C,hC,hb⟩ := ho.exists_pos
  obtain ⟨B,_,hB⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hb.bound
  refine ⟨C,max B 1,hC,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro w hw
  have hh := hB ((le_max_left B 1).trans hw)
  simpa only [eval_pow,eval_X,norm_inv,norm_pow,div_eq_mul_inv] using hh

/-- Proposition 9.2, Step 1: the full O(|E|^(-2q)) estimate printed
for the large upper semicircle. -/
lemma boundary_energy_sharp_decay (f : Flux) (x : ℝ) (hx : x ∈ band) :
    ∃ C B : ℝ, 0 < B ∧ ∀ w : ℂ, B ≤ ‖w‖ →
      ‖boundaryEnergyIntegrand f x w‖ ≤ C/‖w‖^(2*f.q) := by
  let p := (P f).map Complex.ofRealHom
  have hd : p.natDegree = f.q := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective,(prop1_polynomial f).2.1]
  have hp : p ≠ 0 := (prop1_polynomial f).1.map Complex.ofRealHom |>.ne_zero
  have ht : Tendsto (fun w : ℂ => ‖p.eval w‖) (cobounded ℂ) atTop :=
    p.tendsto_norm_atTop (by rw [degree_eq_natDegree hp,hd]; exact_mod_cast f.q_pos)
      tendsto_norm_cobounded_atTop
  obtain ⟨B₁,_,hB₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (ht.eventually (eventually_ge_atTop (8:ℝ)))
  obtain ⟨C,B₂,hC,hB₂,hB₂b⟩ := polynomial_inverse_degree_decay (p^2) (pow_ne_zero _ hp)
  refine ⟨64*C,max B₁ B₂,hB₂.trans_le (le_max_right _ _),?_⟩
  intro w hw
  have hn : 8 ≤ ‖p.eval w‖ := hB₁ ((le_max_left _ _).trans hw)
  have hnorm : ‖energyLevel f w‖ = ‖p.eval w‖/4 := by
    simp only [energyLevel,norm_div,Complex.norm_ofNat,p]
  have hroot : energyBoundaryRoot f w = bandRoot (energyLevel f w) := by
    apply ite_eq_right_iff.mpr
    rintro ⟨hi,hs⟩
    exfalso
    have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hi]
    have hh : ‖energyLevel f w‖ < 1 := by
      rw [← he,energyLevel_real,Complex.norm_real,Real.norm_eq_abs]
      exact hs
    rw [hnorm] at hh
    linarith
  have hb := exterior_integrand_norm_bound (energyLevel f w) x (abs_lt.mpr hx)
    (by rw [hnorm]; linarith)
  have hdec := hB₂b w ((le_max_right _ _).trans hw)
  rw [eval_pow,norm_inv,norm_pow,natDegree_pow,hd] at hdec
  calc
    ‖boundaryEnergyIntegrand f x w‖ ≤ 4/‖energyLevel f w‖^2 := by
      simpa only [boundaryEnergyIntegrand,hroot] using hb
    _ = 64*(‖p.eval w‖^2)⁻¹ := by rw [hnorm]; field_simp <;> norm_num
    _ ≤ 64*(C/‖w‖^(2*f.q)) := mul_le_mul_of_nonneg_left hdec (by norm_num)
    _ = _ := by ring

end HarperSquare.EdgeSteps

