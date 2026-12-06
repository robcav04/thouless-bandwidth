import HarperSquare.ProveEdges.SimpleEdgeResidue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Filter Set
namespace HarperSquare.EdgeSteps
open ProveEdges

/-- Proposition 9.2, Step 2d: the square-root singularity, retaining
its full local order before concluding that the small arc vanishes. -/
lemma simple_edge_square_limit (f : Flux) (x l E : ℝ) (hx : x ∈ band)
    (hl : l = -1 ∨ l = 1) (hE : (P f).eval E = 4*l)
    (hd : (P f).derivative.eval E ≠ 0) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*(boundaryEnergyIntegrand f x w)^2)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ))
      (𝓝 (((l:ℂ)-(x:ℂ))^2*((l:ℂ)+(l:ℂ))*(((P f).derivative.eval E/4:ℝ):ℂ))⁻¹) := by
  have hlclosed : l ∈ closedBand := by rcases hl with rfl | rfl <;> constructor <;> norm_num
  have hlsq : (l:ℂ)^2 = 1 := by rcases hl with rfl | rfl <;> norm_num
  have hlev : energyLevel f E = (l:ℂ) := by rw [energyLevel_real,hE]; push_cast; ring
  have hfilter : 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ) ≤ 𝓝[≠] (E:ℂ) := by
    apply nhdsWithin_mono
    intro w hw he
    have hwne : w ≠ (E:ℂ) := by
      intro hz
      rw [hz] at hw
      simpa using hw
    exact hwne (Set.mem_singleton_iff.mp he)
  have hsl := (energyLevel_derivative f E).tendsto_slope.mono_left hfilter
  have hsn : ((((P f).derivative.eval E/4:ℝ):ℂ)) ≠ 0 := by
    exact_mod_cast div_ne_zero hd (by norm_num : (4:ℝ) ≠ 0)
  have hz : Tendsto (energyLevel f) (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 (l:ℂ)) := by
    rw [← hlev]
    exact (energyLevel_analytic f E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlx : (l:ℂ)-(x:ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (by rcases hl with rfl | rfl <;> linarith [hx.1,hx.2] : l ≠ x))
  have hll : (l:ℂ)+(l:ℂ) ≠ 0 := by rcases hl with rfl | rfl <;> norm_num
  have hlim := ((((hz.sub_const (x:ℂ)).pow 2).mul (hz.add_const (l:ℂ))).mul hsl).inv₀
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlx) hll) hsn)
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
  have hsm : energyLevel f w-(l:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (upper_energyLevel_avoids_closed f w hw l hlclosed)
  have hsp : energyLevel f w+(l:ℂ) ≠ 0 := by
    rw [← sub_neg_eq_add,← Complex.ofReal_neg]
    apply sub_ne_zero.mpr (upper_energyLevel_avoids_closed f w hw (-l) ?_)
    rcases hl with rfl | rfl <;> constructor <;> norm_num
  rw [boundaryEnergyIntegrand,energyBoundaryRoot_upper f w hw,inv_pow,mul_pow,
    bandRoot_sq _ (exteriorComplex_ne_zero _ hext),slope_def_field,hlev]
  have hfactor : (energyLevel f w)^2-1 =
      (energyLevel f w-(l:ℂ))*(energyLevel f w+(l:ℂ)) := by linear_combination hlsq
  rw [hfactor]
  field_simp
  <;> ring

theorem simple_edge_half_power_bound (f : Flux) (x l E : ℝ) (hx : x ∈ band)
    (hl : l = -1 ∨ l = 1) (hE : (P f).eval E = 4*l)
    (hd : (P f).derivative.eval E ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ),
      ‖boundaryEnergyIntegrand f x w‖ ≤ C/Real.sqrt ‖w-(E:ℂ)‖ := by
  let L : ℂ := (((l:ℂ)-(x:ℂ))^2*((l:ℂ)+(l:ℂ))*(((P f).derivative.eval E/4:ℝ):ℂ))⁻¹
  let B := ‖L‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have ht := (simple_edge_square_limit f x l E hx hl hE hd).norm
  have hb : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ),
      ‖w-(E:ℂ)‖*‖boundaryEnergyIntegrand f x w‖^2 ≤ B := by
    have hh := ht.eventually (Iio_mem_nhds (show ‖L‖ < B by dsimp [B]; linarith))
    exact hh.mono (fun w hw => by simpa only [norm_mul,norm_pow] using hw.le)
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hB,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with w hw hup
  have hn : 0 < ‖w-(E:ℂ)‖ := norm_pos_iff.mpr (by
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at hh
    exact hup.ne' hh)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hn)).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hB.le]
  nlinarith

end HarperSquare.EdgeSteps
