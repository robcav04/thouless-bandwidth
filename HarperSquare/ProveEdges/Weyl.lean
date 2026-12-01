import HarperSquare.Core
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
open scoped InnerProductSpace
open Set Module
namespace HarperSquare.ProveEdges

section Symmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {n : ℕ} {T S : E →ₗ[ℂ] E}

/-- The diagonal quadratic form used in Weyl's monotonicity inequality,
invoked in Proposition 9.5's common-upper-matrix argument. -/
lemma spectral_quadratic (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (v : E) :
    (⟪v, T v⟫_ℂ).re = ∑ j, hT.eigenvalues hn j *
      ‖(hT.eigenvectorBasis hn).repr v j‖^2 := by
  let b := hT.eigenvectorBasis hn
  rw [← b.repr.inner_map_map]
  simp only [PiLp.inner_apply]
  change Complex.reCLM (∑ j, ⟪b.repr v j, b.repr (T v) j⟫_ℂ) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [b]
  rw [hT.eigenvectorBasis_apply_self_apply hn v j]
  simp [RCLike.inner_apply, Complex.sq_norm, Complex.normSq_apply]
  <;> ring

lemma basis_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (v : E) :
    ‖v‖^2 = ∑ j, ‖b.repr v j‖^2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]

lemma basis_coord_zero_of_span {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (s : Set ι) (v : E)
    (hv : v ∈ Submodule.span ℂ (b '' s)) (j : ι) (hj : j ∉ s) : b.repr v j = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, hk, rfl⟩ := hv
    have hkj : k ≠ j := by intro h; exact hj (h ▸ hk)
    simp [hkj, b.repr_self, PiLp.single_apply]
  | zero => simp
  | add v w _ _ hv hw => simp [hv, hw]
  | smul a v _ hv => simp [hv]

lemma spectral_quadratic_lower (hT : T.IsSymmetric) (hn : finrank ℂ E = n)
    (s : Set (Fin n)) (a : ℝ) (hs : ∀ j ∈ s, a ≤ hT.eigenvalues hn j)
    (v : E) (hv : v ∈ Submodule.span ℂ ((hT.eigenvectorBasis hn) '' s)) :
    a*‖v‖^2 ≤ (⟪v, T v⟫_ℂ).re := by
  rw [spectral_quadratic hT hn, basis_norm_sq (hT.eigenvectorBasis hn), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ s
  · exact mul_le_mul_of_nonneg_right (hs j hj) (sq_nonneg _)
  · rw [basis_coord_zero_of_span _ s v hv j hj]
    simp

lemma spectral_quadratic_upper (hT : T.IsSymmetric) (hn : finrank ℂ E = n)
    (s : Set (Fin n)) (a : ℝ) (hs : ∀ j ∈ s, hT.eigenvalues hn j ≤ a)
    (v : E) (hv : v ∈ Submodule.span ℂ ((hT.eigenvectorBasis hn) '' s)) :
    (⟪v, T v⟫_ℂ).re ≤ a*‖v‖^2 := by
  rw [spectral_quadratic hT hn, basis_norm_sq (hT.eigenvectorBasis hn), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ s
  · exact mul_le_mul_of_nonneg_right (hs j hj) (sq_nonneg _)
  · rw [basis_coord_zero_of_span _ s v hv j hj]
    simp

/-- Weyl's monotonicity inequality at each rank. This supplies the exact
operator-order step cited in the proof of Proposition 9.5. -/
lemma weyl_monotonicity (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n)
    (horder : ∀ v : E, (⟪v, T v⟫_ℂ).re ≤ (⟪v, S v⟫_ℂ).re) (i : Fin n) :
    hT.eigenvalues hn i ≤ hS.eigenvalues hn i := by
  classical
  let bT := hT.eigenvectorBasis hn
  let bS := hS.eigenvectorBasis hn
  let U := Submodule.span ℂ (bT '' Iic i)
  let V := Submodule.span ℂ (bS '' Ici i)
  have hdimU : finrank ℂ U = i.val+1 := by
    have he : bT '' Iic i = Set.range (fun j : Iic i => bT j) := by ext; simp
    have hd := finrank_span_eq_card (bT.orthonormal.linearIndependent.comp
      (fun j : Iic i => (j:Fin n)) Subtype.val_injective)
    have hc : Fintype.card (Iic i) = i.val+1 := by simpa using (Fin.card_Iic i)
    have hdim := (LinearEquiv.ofEq U _ (congrArg (Submodule.span ℂ) he)).finrank_eq
    exact hdim.trans (by simpa only [Function.comp_def] using hd.trans hc)
  have hdimV : finrank ℂ V = n-i.val := by
    have he : bS '' Ici i = Set.range (fun j : Ici i => bS j) := by ext; simp
    have hd := finrank_span_eq_card (bS.orthonormal.linearIndependent.comp
      (fun j : Ici i => (j:Fin n)) Subtype.val_injective)
    have hc : Fintype.card (Ici i) = n-i.val := by simpa using (Fin.card_Ici i)
    have hdim := (LinearEquiv.ofEq V _ (congrArg (Submodule.span ℂ) he)).finrank_eq
    exact hdim.trans (by simpa only [Function.comp_def] using hd.trans hc)
  have hinter : U ⊓ V ≠ ⊥ := by
    intro hh
    have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hle := (U ⊔ V).finrank_le
    rw [hh, finrank_bot, hdimU, hdimV, add_zero] at hd
    rw [hn] at hle
    have := i.isLt
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
  have hl := spectral_quadratic_lower hT hn (Iic i) (hT.eigenvalues hn i)
    (fun j hj => hT.eigenvalues_antitone hn hj) v hv.1
  have hu := spectral_quadratic_upper hS hn (Ici i) (hS.eigenvalues hn i)
    (fun j hj => hS.eigenvalues_antitone hn hj) v hv.2
  have hprod : hT.eigenvalues hn i * ‖v‖^2 ≤ hS.eigenvalues hn i * ‖v‖^2 :=
    hl.trans ((horder v).trans hu)
  exact (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))).mp hprod

/-- Proposition 9.5: sum the two rankwise increases to a common upper
Hermitian operator. -/
lemma sum_motion_le_common_upper (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    {C : E →ₗ[ℂ] E} (hC : C.IsSymmetric) (hn : finrank ℂ E = n)
    (hTC : ∀ v : E, (⟪v, T v⟫_ℂ).re ≤ (⟪v, C v⟫_ℂ).re)
    (hSC : ∀ v : E, (⟪v, S v⟫_ℂ).re ≤ (⟪v, C v⟫_ℂ).re) :
    (∑ i, |hT.eigenvalues hn i-hS.eigenvalues hn i|) ≤
      2*(LinearMap.trace ℂ E C).re-(LinearMap.trace ℂ E T).re-
        (LinearMap.trace ℂ E S).re := by
  have htc : (LinearMap.trace ℂ E C).re = ∑ i, hC.eigenvalues hn i :=
    hC.re_trace_eq_sum_eigenvalues hn
  have htt : (LinearMap.trace ℂ E T).re = ∑ i, hT.eigenvalues hn i :=
    hT.re_trace_eq_sum_eigenvalues hn
  have hts : (LinearMap.trace ℂ E S).re = ∑ i, hS.eigenvalues hn i :=
    hS.re_trace_eq_sum_eigenvalues hn
  rw [htc, htt, hts]
  calc
    _ ≤ ∑ i, (2*hC.eigenvalues hn i-hT.eigenvalues hn i-hS.eigenvalues hn i) := by
      apply Finset.sum_le_sum
      intro i _
      have ht := weyl_monotonicity hT hC hn hTC i
      have hs := weyl_monotonicity hS hC hn hSC i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Proposition 9.5's positive/negative decomposition step. Taking
C=T+P=S+N turns the summed motion into tr(P)+tr(N). -/
lemma sum_motion_le_decomposition (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    {P N : E →ₗ[ℂ] E} (hP : P.IsSymmetric) (hn : finrank ℂ E = n)
    (hPn : ∀ v : E, 0 ≤ (⟪v, P v⟫_ℂ).re)
    (hNn : ∀ v : E, 0 ≤ (⟪v, N v⟫_ℂ).re)
    (hdecomp : T+P = S+N) :
    (∑ i, |hT.eigenvalues hn i-hS.eigenvalues hn i|) ≤
      (LinearMap.trace ℂ E P).re+(LinearMap.trace ℂ E N).re := by
  have hTC : ∀ v : E, (⟪v, T v⟫_ℂ).re ≤ (⟪v, (T+P) v⟫_ℂ).re := by
    intro v
    simpa only [LinearMap.add_apply, inner_add_right, Complex.add_re,
      le_add_iff_nonneg_right] using hPn v
  have hSC : ∀ v : E, (⟪v, S v⟫_ℂ).re ≤ (⟪v, (T+P) v⟫_ℂ).re := by
    intro v
    rw [hdecomp]
    simpa only [LinearMap.add_apply, inner_add_right, Complex.add_re,
      le_add_iff_nonneg_right] using hNn v
  have h := sum_motion_le_common_upper hT hS (hT.add hP) hn hTC hSC
  have htr := congrArg (fun L : E →ₗ[ℂ] E => (LinearMap.trace ℂ E L).re) hdecomp
  simp only [map_add, Complex.add_re] at h htr
  linarith

/-- A positive scalar times a self outer product, used for the two
spectral parts of a single-bond Hermitian perturbation. -/
def selfRank (a : ℝ) (w : E) : E →ₗ[ℂ] E :=
  (a:ℂ) • (InnerProductSpace.rankOne ℂ w w).toLinearMap

lemma selfRank_symmetric (a : ℝ) (w : E) : (selfRank a w).IsSymmetric := by
  exact LinearMap.IsSymmetric.smul (by simp)
    (InnerProductSpace.isSymmetric_rankOne_self w)

lemma selfRank_nonnegative (a : ℝ) (ha : 0 ≤ a) (w v : E) :
    0 ≤ (⟪v, selfRank a w v⟫_ℂ).re := by
  change 0 ≤ (⟪v, (a:ℂ) • (InnerProductSpace.rankOne ℂ w w v)⟫_ℂ).re
  rw [inner_smul_right, InnerProductSpace.inner_right_rankOne_apply]
  have hp : 0 ≤ (⟪v,w⟫_ℂ*⟪w,v⟫_ℂ).re := by
    have he : (⟪v,w⟫_ℂ*⟪w,v⟫_ℂ).re = ‖⟪v,w⟫_ℂ*⟪w,v⟫_ℂ‖ :=
      inner_mul_symm_re_eq_norm (𝕜 := ℂ) v w
    rw [he]
    exact norm_nonneg _
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using mul_nonneg ha hp

lemma selfRank_trace (a : ℝ) (w : E) :
    (LinearMap.trace ℂ E (selfRank a w)).re = a*‖w‖^2 := by
  unfold selfRank
  rw [map_smul]
  change (((a:ℂ) * (InnerProductSpace.rankOne ℂ w w).trace ℂ E)).re = _
  rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Proposition 9.5: a single Hermitian bond change of modulus a has
positive and negative parts of trace a. This gives the trace-norm bound
2a in the preprint, with its explicit common upper operator. -/
lemma sum_motion_le_single_bond (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (a : ℝ) (ha : 0 ≤ a)
    (hchange : S-T = (a:ℂ) • ((InnerProductSpace.rankOne ℂ x y).toLinearMap +
      (InnerProductSpace.rankOne ℂ y x).toLinearMap)) :
    (∑ i, |hT.eigenvalues hn i-hS.eigenvalues hn i|) ≤ 2*a := by
  let P := selfRank (a/2) (x+y)
  let N := selfRank (a/2) (x-y)
  have hparts : P-N = S-T := by
    rw [hchange]
    ext v
    simp only [P, N, selfRank, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_add_left, inner_sub_left]
    push_cast
    module
  have hcommon : T+P = S+N := by
    have hh := sub_eq_sub_iff_add_eq_add.mp hparts
    simpa only [add_comm] using hh
  have hP : (LinearMap.trace ℂ E P).re = a := by
    rw [selfRank_trace, norm_add_sq (𝕜 := ℂ), hx, hy, hxy]
    simp
    <;> ring
  have hN : (LinearMap.trace ℂ E N).re = a := by
    rw [selfRank_trace, norm_sub_sq (𝕜 := ℂ), hx, hy, hxy]
    simp
    <;> ring
  have hh := sum_motion_le_decomposition hT hS (selfRank_symmetric _ _) hn
    (selfRank_nonnegative (a/2) (by positivity) (x+y))
    (selfRank_nonnegative (a/2) (by positivity) (x-y)) hcommon
  rw [hP, hN] at hh
  linarith

/-- The same single-bond trace estimate with an arbitrary complex bond
increment; absorb its phase into one endpoint vector. -/
lemma sum_motion_le_complex_bond (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (δ : ℂ)
    (hchange : S-T = δ • (InnerProductSpace.rankOne ℂ x y).toLinearMap+
      star δ • (InnerProductSpace.rankOne ℂ y x).toLinearMap) :
    (∑ i, |hT.eigenvalues hn i-hS.eigenvalues hn i|) ≤ 2*‖δ‖ := by
  by_cases hδ : δ = 0
  · simp only [hδ, zero_smul, star_zero, add_zero] at hchange
    have he : S = T := sub_eq_zero.mp hchange
    subst S
    simp [hδ]
  · let c : ℂ := star δ/(‖δ‖:ℂ)
    let y' := c • y
    have hnδ : (‖δ‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hδ)
    have hc : ‖c‖ = 1 := by
      simp [c, norm_div, norm_star, hy, norm_ne_zero_iff.mpr hδ]
    have hy' : ‖y'‖ = 1 := by simp [y', norm_smul, hc, hy]
    have hxy' : ⟪x,y'⟫_ℂ = 0 := by simp [y', inner_smul_right, hxy]
    have hphase : S-T = (‖δ‖:ℂ) •
        ((InnerProductSpace.rankOne ℂ x y').toLinearMap+
          (InnerProductSpace.rankOne ℂ y' x).toLinearMap) := by
      rw [hchange]
      ext v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, y', inner_smul_left, smul_smul,
        smul_add, c, star_div₀, star_star, Complex.star_def, map_div₀,
        Complex.conj_conj, Complex.conj_ofReal]
      field_simp [hnδ]
      <;> module
    exact sum_motion_le_single_bond hT hS hn x y' hx hy' hxy' ‖δ‖ (norm_nonneg _) hphase

end Symmetric
end HarperSquare.ProveEdges
