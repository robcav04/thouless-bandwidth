import HarperSquare.ProveSiteRes.FreeSymmetry

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem cosine_fibre_countable (c : ℝ) : Set.Countable {x : ℝ | Real.cos x = c} := by
  classical
  by_cases h : ∃ x : ℝ, Real.cos x = c
  · obtain ⟨x,hx⟩ := h
    apply ((Set.countable_range (fun n : ℤ => 2*n*Real.pi+x)).union
      (Set.countable_range (fun n : ℤ => 2*n*Real.pi-x))).mono
    intro y hy
    obtain ⟨n,hn | hn⟩ := Real.cos_eq_cos_iff.mp (hx.trans hy.symm)
    · exact Or.inl ⟨n,hn.symm⟩
    · exact Or.inr ⟨n,hn.symm⟩
  · have he : {x : ℝ | Real.cos x = c} = ∅ := by ext x; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]; exact fun hx => h ⟨x,hx⟩
    rw [he]
    exact countable_empty

theorem angle_cosine_fibre_null (c : ℝ) : angleLaw {x : ℝ | Real.cos x = c} = 0 := by
  have hz := (cosine_fibre_countable c).measure_zero (μ := volume)
  rw [angleLaw,Measure.smul_apply,smul_eq_mul]
  have hh : volume.restrict (Ioc 0 (2*Real.pi)) {x : ℝ | Real.cos x = c} = 0 := by
    rw [Measure.restrict_apply (cosine_fibre_countable c).measurableSet]
    exact measure_mono_null inter_subset_left hz
  rw [hh,mul_zero]

/-- A.1: the Fourier pushforward has no atoms, since each fixed first
angle leaves a countable level set of the second cosine. -/
theorem free_no_atoms (t : ℝ) : freeLaw {t} = 0 := by
  rw [freeLaw,Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  change angleLaw.prod angleLaw {p : ℝ × ℝ | 2*Real.cos p.1+2*Real.cos p.2 ∈ ({t}:Set ℝ)} = 0
  rw [Measure.prod_apply (by measurability)]
  have he (a : ℝ) : angleLaw ((Prod.mk a) ⁻¹'
      {p : ℝ × ℝ | 2*Real.cos p.1+2*Real.cos p.2 ∈ ({t}:Set ℝ)}) = 0 := by
    have hf : (Prod.mk a) ⁻¹'
        {p : ℝ × ℝ | 2*Real.cos p.1+2*Real.cos p.2 ∈ ({t}:Set ℝ)} =
        {b : ℝ | Real.cos b = (t-2*Real.cos a)/2} := by
      ext b
      simp only [mem_preimage,mem_setOf_eq,mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hf]
    exact angle_cosine_fibre_null _
  simp only [he,lintegral_zero]

end HarperSquare.ProveSiteRes
