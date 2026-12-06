import HarperSquare.ProveEdges.InteriorResidue
import HarperSquare.ProveEdges.StrictBoundaryArcs

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter
namespace HarperSquare.ProveEdges

lemma tendsto_zero_of_complex_square {α : Type*} {l : Filter α} (F : α → ℂ)
    (h : Tendsto (fun t => (F t)^2) l (𝓝 0)) : Tendsto F l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h.norm
  simpa only [Function.comp_def, norm_pow, Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero] using hh

lemma upper_energyLevel_avoids_closed (f : Flux) (w : ℂ) (hw : 0 < w.im)
    (s : ℝ) (hs : s ∈ closedBand) : energyLevel f w ≠ (s:ℂ) := by
  intro he
  have hh := upper_energyLevel_exterior f w hw
  rw [he] at hh
  have ho : 1 < |s| := by
    simpa only [exteriorComplex, mem_setOf_eq, Complex.ofReal_im, ne_self_iff_false,
      false_or, Complex.ofReal_re] using hh
  exact (not_lt_of_ge (abs_le.mpr hs)) ho

/-- A simple band edge leaves zero small-arc residue, Proposition
9.2, Step 2d. Squaring removes the local square-root branch. -/
lemma simple_edge_boundary_residue (f : Flux) (x ℓ E : ℝ) (hx : x ∈ band)
    (hℓ : ℓ = -1 ∨ ℓ = 1) (hE : (P f).eval E = 4*ℓ)
    (hd : (P f).derivative.eval E ≠ 0) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*boundaryEnergyIntegrand f x w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 0) := by
  have hℓclosed : ℓ ∈ closedBand := by rcases hℓ with rfl | rfl <;> constructor <;> norm_num
  have hℓsq : (ℓ:ℂ)^2 = 1 := by rcases hℓ with rfl | rfl <;> norm_num
  have hlev : energyLevel f E = (ℓ:ℂ) := by
    rw [energyLevel_real, hE]
    push_cast
    ring
  have hfilter : 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ) ≤ 𝓝[≠] (E:ℂ) := by
    apply nhdsWithin_mono
    intro w hw
    change w ≠ (E:ℂ)
    intro he
    simpa [he] using hw
  have hsl := (energyLevel_derivative f E).tendsto_slope.mono_left hfilter
  have hsn : ((((P f).derivative.eval E/4:ℝ):ℂ)) ≠ 0 := by
    exact_mod_cast div_ne_zero hd (by norm_num : (4:ℝ) ≠ 0)
  have hz : Tendsto (energyLevel f) (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 (ℓ:ℂ)) := by
    rw [← hlev]
    exact (energyLevel_analytic f E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hℓx : (ℓ:ℂ)-(x:ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (by rcases hℓ with rfl | rfl <;> linarith [hx.1,hx.2] : ℓ ≠ x))
  have hℓℓ : (ℓ:ℂ)+(ℓ:ℂ) ≠ 0 := by rcases hℓ with rfl | rfl <;> norm_num
  have hlim := ((tendsto_id.sub_const (E:ℂ)).mono_left nhdsWithin_le_nhds).div
    (((hz.sub_const (x:ℂ)).pow 2).mul (hz.add_const (ℓ:ℂ)) |>.mul hsl)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hℓx) hℓℓ) hsn)
  simp only [sub_self, zero_div] at hlim
  apply tendsto_zero_of_complex_square
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne : w-(E:ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at hh
    exact hw.ne' hh
  have hext := upper_energyLevel_exterior f w hw
  have hroot := bandRoot_ne_zero _ hext
  have hsx : energyLevel f w-(x:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (upper_energyLevel_avoids_closed f w hw x ⟨hx.1.le,hx.2.le⟩)
  have hsm : energyLevel f w-(ℓ:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (upper_energyLevel_avoids_closed f w hw ℓ hℓclosed)
  have hsp : energyLevel f w+(ℓ:ℂ) ≠ 0 := by
    rw [← sub_neg_eq_add, ← Complex.ofReal_neg]
    apply sub_ne_zero.mpr (upper_energyLevel_avoids_closed f w hw (-ℓ) ?_)
    rcases hℓ with rfl | rfl <;> constructor <;> norm_num
  dsimp only [Pi.div_apply, id_eq]
  rw [boundaryEnergyIntegrand, energyBoundaryRoot_upper f w hw, mul_pow,
    inv_pow, mul_pow, bandRoot_sq _ (exteriorComplex_ne_zero _ hext),
    slope_def_field, hlev]
  have hfactor : (energyLevel f w)^2-1 = (energyLevel f w-(ℓ:ℂ))*(energyLevel f w+(ℓ:ℂ)) := by
    linear_combination hℓsq
  rw [hfactor]
  field_simp
  <;> ring

end HarperSquare.ProveEdges

