import HarperSquare.ProveWalk.RegularFixedGerms
import HarperSquare.ProveWalk.FixedOrbitInitial
import HarperSquare.ProveWalk.CutTraceZero

/-! Proposition 7.3 Step 1: the two explicit fixed loci,
reality of the level trace on them, and the Cayley disk condition.
At a nonzero level no finite affine point lies over u=+i or -i. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.ProveWalk

lemma inv_conj_of_unit (z : ℂ) (hz : ‖z‖ = 1) : (conj z)⁻¹ = z := by
  have hn : z ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  have hcn : conj z ≠ 0 := by
    intro he
    apply hn
    have h := congrArg (conj : ℂ → ℂ) he
    simpa only [Complex.conj_conj,map_zero] using h
  have hmul : z*conj z = 1 := by
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one] using (Complex.mul_conj z)
  apply mul_right_cancel₀ hcn
  rw [inv_mul_cancel₀ hcn,hmul]

lemma layer_disk_of_im_pos (u : ℂ) (hu : 0 < u.im) : ‖layerMultiplier u‖ < 1 := by
  have hsq : ‖u+Complex.I‖^2-‖u-Complex.I‖^2 = 4*u.im := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.I_re,Complex.I_im,add_zero,sub_zero]
    ring
  have hden : 0 < ‖u+Complex.I‖ := by nlinarith [norm_nonneg (u-Complex.I),norm_nonneg (u+Complex.I)]
  have hnorm : ‖u-Complex.I‖ < ‖u+Complex.I‖ := by
    nlinarith [norm_nonneg (u-Complex.I),norm_nonneg (u+Complex.I)]
  unfold layerMultiplier
  rw [norm_div]
  exact (div_lt_one hden).mpr hnorm

lemma odd_fixed_locus_point (f : Flux) (hq : Odd f.q) (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    Preprint.complexReflection f (u,zOdd f*(R:ℂ)) = (u,zOdd f*(R:ℂ)) := by
  have hroot := (Preprint.odd_reflection_phase f hq).1
  have hz : ‖zOdd f‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hroot f.q_pos.ne'
  have hmul : zOdd f*conj (zOdd f) = 1 := by
    simpa only [Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one] using Complex.mul_conj (zOdd f)
  apply Prod.ext
  · simpa only [Preprint.complexReflection,if_pos hq] using inv_conj_of_unit u hu
  · simp only [Preprint.complexReflection,if_pos hq,map_mul,Complex.conj_ofReal]
    calc zOdd f^2*(conj (zOdd f)*(R:ℂ)) = (zOdd f*conj (zOdd f))*(zOdd f*(R:ℂ)) := by ring
         _ = zOdd f*(R:ℂ) := by rw [hmul,one_mul]

lemma even_fixed_locus_point (f : Flux) (hq : Even f.q) (A : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    Preprint.complexReflection f (Complex.I*(A:ℂ),z) = (Complex.I*(A:ℂ),z) := by
  have hno : ¬ Odd f.q := by rintro ⟨b,hb⟩; obtain ⟨a,ha⟩ := hq; omega
  apply Prod.ext
  · simp only [Preprint.complexReflection,if_neg hno,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_neg]
  · simpa only [Preprint.complexReflection,if_neg hno] using inv_conj_of_unit z hz

lemma trace_real_of_complex_fixed (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hfix : Preprint.complexReflection f (u,z) = (u,z)) : (D f u z).im = 0 := by
  have he := (Preprint.reflection_identities f u z hu hz).2.2.2.1
  rw [hfix] at he
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith

lemma nonzero_level_off_channels (f : Flux) (x : ℝ) (hx : 0 < |x|) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hlevel : D f u z = (4*x:ℂ)) : u^2+1 ≠ 0 := by
  intro he
  have hf : (u-Complex.I)*(u+Complex.I) = u^2+1 := by
    calc (u-Complex.I)*(u+Complex.I) = u^2-Complex.I^2 := by ring
         _ = u^2+1 := by rw [Complex.I_sq]; ring
  have hmul : (u-Complex.I)*(u+Complex.I) = 0 := by rw [hf,he]
  have hcut := trace_at_channels f z
  have hD : D f u z = 0 := by
    rcases mul_eq_zero.mp hmul with h | h
    · rw [sub_eq_zero.mp h]
      exact hcut.1
    · have hui : u = -Complex.I := by linear_combination h
      rw [hui]
      exact hcut.2
  rw [hD] at hlevel
  have hr := congrArg Complex.re hlevel
  norm_num at hr
  have hx0 : x = 0 := by linarith
  rw [hx0,abs_zero] at hx
  exact (lt_irrefl 0) hx

end HarperSquare.ProveWalk
