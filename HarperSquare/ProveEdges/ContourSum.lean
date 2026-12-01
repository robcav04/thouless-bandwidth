import HarperSquare.ProveEdges.EnergyContourBalance
import HarperSquare.ProveEdges.TouchAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set
namespace HarperSquare.ProveEdges

lemma imaginary_residue_real (a : ℝ) :
    (-Real.pi*Complex.I*(Complex.I/(a:ℂ))).re = Real.pi/a ∧
    (-Real.pi*Complex.I*(-Complex.I/(a:ℂ))).re = -Real.pi/a := by
  have hp : -Real.pi*Complex.I*(Complex.I/(a:ℂ)) = ((Real.pi/a:ℝ):ℂ) := by
    push_cast
    simp only [div_eq_mul_inv]
    linear_combination -(Real.pi:ℂ)*(a:ℂ)⁻¹*Complex.I_sq
  have hm : -Real.pi*Complex.I*(-Complex.I/(a:ℂ)) = ((-Real.pi/a:ℝ):ℂ) := by
    push_cast
    simp only [div_eq_mul_inv]
    linear_combination (Real.pi:ℂ)*(a:ℂ)⁻¹*Complex.I_sq
  constructor <;> simpa only [hp, hm, Complex.ofReal_re]

lemma interior_residue_real (f : Flux) (x E : ℝ) (hE : E ∈ levelRoots f x) :
    (-Real.pi*Complex.I*energyBoundaryResidue f x E).re =
      -Real.pi/((|(P f).derivative.eval E|/4)*Real.sqrt (1-x^2)) := by
  rw [energyBoundaryResidue, if_pos ((mem_levelRoots_iff f x E).mp hE)]
  simpa only [Complex.ofReal_mul] using
    (imaginary_residue_real ((|(P f).derivative.eval E|/4)*Real.sqrt (1-x^2))).2

lemma tip_residue_real (f : Flux) (x ℓ E : ℝ) (hx : x ∈ band)
    (hℓ : ℓ = -1 ∨ ℓ = 1) (hE : E ∈ levelRoots f ℓ) :
    (-Real.pi*Complex.I*energyBoundaryResidue f x E).re =
      if (P f).derivative.eval E = 0 then
        Real.pi/((1-ℓ*x)*Real.sqrt (|(P f).derivative.derivative.eval E/4|)) else 0 := by
  have he := (mem_levelRoots_iff f ℓ E).mp hE
  have hnot : (P f).eval E ≠ 4*x := by
    rw [he]
    intro hh
    rcases hℓ with rfl | rfl <;> linarith [hx.1,hx.2]
  have hs : (P f).eval E/4 = ℓ := by rw [he]; ring
  rw [energyBoundaryResidue, if_neg hnot]
  split_ifs with hd
  · rw [hs]
    exact (imaginary_residue_real _).1
  · simp

lemma weighted_interior_residue_sum (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (f.q:ℝ)/4*(1-x^2)*(∑ E ∈ levelRoots f x,
      (-Real.pi*Complex.I*energyBoundaryResidue f x E).re) = -Real.pi*weightedHeight f x := by
  classical
  have hs : 0 < Real.sqrt (1-x^2) :=
    Real.sqrt_pos.mpr (by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)])
  have hsq := Real.sq_sqrt (by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)] : 0 ≤ 1-x^2)
  rw [weightedHeight, g]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  rw [interior_residue_real f x E hE]
  dsimp [rootWeight]
  have hd := ((prop1_simple_roots f x hx).2 E hE).2
  have hdn := abs_ne_zero.mpr hd
  generalize ht : Real.sqrt (1-x^2) = t at *
  rw [← hsq]
  field_simp
  <;> ring

lemma weighted_tip_residue_sum (f : Flux) (x ℓ : ℝ) (hx : x ∈ band)
    (hℓ : ℓ = -1 ∨ ℓ = 1) :
    (f.q:ℝ)/4*(1-x^2)*(∑ E ∈ levelRoots f ℓ,
      (-Real.pi*Complex.I*energyBoundaryResidue f x E).re) =
      Real.pi*touchingMass f ℓ*(1+ℓ*x) := by
  classical
  have hden : 1-ℓ*x ≠ 0 := by rcases hℓ with rfl | rfl <;> linarith [hx.1,hx.2]
  have hw : (1-x^2)/(1-ℓ*x) = 1+ℓ*x := by
    apply (div_eq_iff hden).mpr
    rcases hℓ with rfl | rfl <;> ring
  rw [touchingMass, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E hE
  rw [tip_residue_real f x ℓ E hx hℓ hE]
  split_ifs with hd
  · simp only [div_eq_mul_inv, mul_inv_rev] at hw ⊢
    calc
      _ = Real.pi*((f.q:ℝ)/4)*((1-x^2)*(1-ℓ*x)⁻¹)*
          (Real.sqrt (|(P f).derivative.derivative.eval E/4|))⁻¹ := by ring
      _ = _ := by rw [hw]; ring
  · simp

/-- All real small-semicircle contributions, with the q/(4π)
normalization and the edge weight from Proposition 9.2, Step 3. -/
lemma weighted_energy_residue_sum (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (f.q:ℝ)/4*(1-x^2)*(∑ E ∈ energyBoundaryBad f x,
      (-Real.pi*Complex.I*energyBoundaryResidue f x E).re) =
      -Real.pi*weightedHeight f x+Real.pi*touchingMass f (-1)*(1-x)+
        Real.pi*touchingMass f 1*(1+x) := by
  classical
  have hdisj (a b : ℝ) (hab : a ≠ b) : Disjoint (levelRoots f a) (levelRoots f b) := by
    apply Finset.disjoint_left.mpr
    intro E ha hb
    have hea := (mem_levelRoots_iff f a E).mp ha
    have heb := (mem_levelRoots_iff f b E).mp hb
    apply hab
    linarith
  rw [energyBoundaryBad, Finset.sum_union (Finset.disjoint_union_right.mpr
    ⟨hdisj x (-1) (by linarith [hx.1]), hdisj x 1 (by linarith [hx.2])⟩),
    Finset.sum_union (hdisj (-1) 1 (by norm_num)), mul_add, mul_add,
    weighted_interior_residue_sum f x hx,
    weighted_tip_residue_sum f x (-1) hx (Or.inl rfl),
    weighted_tip_residue_sum f x 1 hx (Or.inr rfl)]
  ring

lemma touching_contour_balance (f : Flux) : TouchContourBalance f := by
  intro x hx
  have hc := energy_real_contour_balance f x hx
  have hco := weighted_boundary_coarea f x
  have hsum := weighted_energy_residue_sum f x hx
  rw [hc] at hco
  apply mul_left_cancel₀ Real.pi_ne_zero
  nlinarith only [hco, hsum]

end HarperSquare.ProveEdges
