import HarperSquare.ProveWalk.FixedOrbitInitial

/-! The reflection table preceding Proposition 7.3:
the actual complex reflection acts on w by -conjugation for odd q
and by conjugation for even q. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.ProveWalk

def reflectionSign (f : Flux) : ℂ := if Odd f.q then -1 else 1

lemma reflection_sign_ne_zero (f : Flux) : reflectionSign f ≠ 0 := by
  unfold reflectionSign
  split_ifs <;> norm_num

lemma layerMultiplier_complexReflection (f : Flux) (u z : ℂ)
    (hu : u ≠ 0) (hui : u ≠ -Complex.I) :
    layerMultiplier (Preprint.complexReflection f (u,z)).1 =
      reflectionSign f*conj (layerMultiplier u) := by
  have hd : u+Complex.I ≠ 0 := by intro he; apply hui; linear_combination he
  have hc : conj u ≠ 0 := by
    intro he
    apply hu
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [Complex.conj_conj,map_zero] using h
  have hdc : conj u-Complex.I ≠ 0 := by
    intro he
    apply hd
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [map_sub,Complex.conj_conj,Complex.conj_I,map_zero,sub_neg_eq_add] using h
  by_cases ho : Odd f.q
  · have he : (conj u)⁻¹+Complex.I = Complex.I*(conj u-Complex.I)/conj u := by
      field_simp [hc]
      <;> ring_nf
      <;> try simp only [Complex.I_sq]
      <;> ring
    have hod : (conj u)⁻¹+Complex.I ≠ 0 := by
      rw [he]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hdc) hc
    simp only [Preprint.complexReflection,reflectionSign,if_pos ho,neg_one_mul]
    unfold layerMultiplier
    simp only [map_div₀,map_sub,map_add,Complex.conj_I,sub_neg_eq_add,← sub_eq_add_neg]
    rw [← neg_div,div_eq_div_iff hod hdc]
    field_simp [hc]
    <;> ring_nf
    <;> try simp only [Complex.I_sq]
    <;> ring
  · have hed : -conj u+Complex.I ≠ 0 := by
      intro he
      apply hdc
      linear_combination -he
    simp only [Preprint.complexReflection,reflectionSign,if_neg ho,one_mul]
    unfold layerMultiplier
    simp only [map_div₀,map_sub,map_add,Complex.conj_I,sub_neg_eq_add,← sub_eq_add_neg]
    apply (div_eq_div_iff hed hdc).mpr
    ring

end HarperSquare.ProveWalk





