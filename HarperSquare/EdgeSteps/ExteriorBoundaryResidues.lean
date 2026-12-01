import HarperSquare.ProveEdges.CauchyLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Polynomial Filter Set
namespace HarperSquare.EdgeSteps
open ProveEdges
attribute [local instance] Classical.propDecidable

/-- Regular real levels, including exterior levels: Rolle's exhaustion
of the critical energies by real roots reduces simplicity to real roots. -/
lemma regular_level_separable (f : Flux) (x : ℝ)
    (hx : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    (complexLevel f (x:ℂ)).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ _ _).mpr
  intro a
  by_cases ha : (complexLevel f (x:ℂ)).eval a = 0
  · right
    change (complexLevel f (x:ℂ)).derivative.eval a ≠ 0
    intro hd
    obtain ⟨_,_,_,_,_,_,_,hsplit⟩ := rolle_count f
    have hpd : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(prop1_polynomial f).2.1]; exact f.q_pos.ne')
    have hroot : ((P f).derivative.map Complex.ofRealHom).IsRoot a := by
      simpa only [IsRoot,complexLevel,derivative_sub,derivative_C,sub_zero,derivative_map] using hd
    obtain ⟨E,hE⟩ := hsplit.mem_range_of_isRoot hpd hroot
    rw [← hE] at ha hd
    have hlev : E ∈ levelRoots f x := by
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (by
        intro hz
        have hn := complexLevel_ne_zero f (x:ℂ)
        apply hn
        rw [complexLevel_real_map,hz,Polynomial.map_zero])).mpr
      have hc : (complexLevel f (x:ℂ)).eval (E:ℂ) =
          (((P f-C (4*x)).eval E:ℝ):ℂ) := by
        rw [complexLevel_real_map]
        exact Polynomial.eval_map_apply Complex.ofRealHom E
      exact Complex.ofReal_injective (hc.symm.trans ha)
    have he : ((P f).derivative.map Complex.ofRealHom).eval (E:ℂ) =
        (((P f).derivative.eval E:ℝ):ℂ) := Polynomial.eval_map_apply Complex.ofRealHom E
    apply hx E hlev
    have hde : ((P f).derivative.map Complex.ofRealHom).eval (E:ℂ) = 0 := by
      simpa only [complexLevel,derivative_sub,derivative_C,sub_zero,derivative_map,Complex.ofRealHom_eq_coe] using hd
    exact Complex.ofReal_injective (he.symm.trans hde)
  · left
    simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id] using ha

def boundarySelected (f : Flux) (a : ℂ) : Prop :=
  0 < a.im ∨ (a.im = 0 ∧ 0 < polynomialImSlope (P f) a)

/-- Real part of the regular upper root sum. Nonreal roots occur in
conjugate pairs; their equal real residues and zero total residue leave
exactly the absolute inverse slopes of the real roots. -/
lemma regular_boundary_residue (f : Flux) (hq : 1 < f.q) (x : ℝ)
    (hx : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    (2*f.q*∑ a ∈ (complexLevel f (x:ℂ)).roots.toFinset.filter
      (boundarySelected f), residueValue f a).re = g f x := by
  classical
  let S := (complexLevel f (x:ℂ)).roots.toFinset
  have hconj (a : ℂ) : conj a ∈ S ↔ a ∈ S := by
    simp only [S,Multiset.mem_toFinset,mem_roots (complexLevel_ne_zero f _),Polynomial.IsRoot]
    have he := complexLevel_conjugate_eval f (x:ℂ) a
    simp only [Complex.conj_ofReal] at he
    rw [he]
    simp
  have hz : ∑ a ∈ S, (residueValue f a).re = 0 := by
    have hh := simple_residues_sum_zero (complexLevel f (x:ℂ)) (complexLevel_monic f _)
      (IsAlgClosed.splits _) (regular_level_separable f x hx) (by rw [complexLevel_degree]; exact hq)
    have he : ∑ a ∈ S, residueValue f a = 0 := by
      simpa only [S,residueValue,complexLevel,derivative_sub,derivative_C,sub_zero,derivative_map] using hh
    simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re he
  let v : ℂ → ℝ := fun a => if 0 < a.im then (residueValue f a).re
    else if a.im < 0 then -(residueValue f a).re else 0
  have hv (a : ℂ) : v (conj a) = -v a := by
    simp only [v,Complex.conj_im,residueValue_conjugate,Complex.conj_re]
    split_ifs <;> try ring
    all_goals exfalso; linarith
  have hs : ∑ a ∈ S, v a = 0 := by
    have he : ∑ a ∈ S, v (conj a) = ∑ a ∈ S, v a := by
      apply Finset.sum_bij (fun a _ => conj a)
      · intro a ha; exact (hconj a).mpr ha
      · intro a ha b hb hab; exact (starRingEnd ℂ).injective hab
      · intro b hb; exact ⟨conj b,(hconj b).mpr hb,by simp⟩
      · intro a ha; rfl
    simp_rw [hv] at he
    rw [Finset.sum_neg_distrib] at he
    linarith
  have hreal : S.filter (fun a => a.im = 0) = (levelRoots f x).image Complex.ofReal := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨ha,hi⟩
      have he : (a.re:ℂ) = a := by apply Complex.ext <;> simp [hi]
      refine ⟨a.re,?_,he⟩
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (by
        intro hz; exact complexLevel_ne_zero f (x:ℂ) (by rw [complexLevel_real_map,hz,Polynomial.map_zero]))).mpr
      have hr : (complexLevel f (x:ℂ)).eval (a.re:ℂ) =
          (((P f-C (4*x)).eval a.re:ℝ):ℂ) := by
        rw [complexLevel_real_map]
        exact Polynomial.eval_map_apply Complex.ofRealHom a.re
      apply Complex.ofReal_injective
      have hroot : (complexLevel f (x:ℂ)).eval a = 0 :=
        (mem_roots (complexLevel_ne_zero f _)).mp (Multiset.mem_toFinset.mp ha)
      exact hr.symm.trans (by rw [he]; exact hroot)
    · rintro ⟨E,hE,rfl⟩
      refine ⟨?_,by simp⟩
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (complexLevel_ne_zero f _)).mpr
      have hr : (complexLevel f (x:ℂ)).eval (E:ℂ) =
          (((P f-C (4*x)).eval E:ℝ):ℂ) := by
        rw [complexLevel_real_map]
        exact Polynomial.eval_map_apply Complex.ofRealHom E
      change (complexLevel f (x:ℂ)).eval (E:ℂ) = 0
      rw [hr]
      have hroot : (P f-C (4*x)).eval E = 0 := (mem_roots (by
        intro hz; exact complexLevel_ne_zero f (x:ℂ) (by rw [complexLevel_real_map,hz,Polynomial.map_zero]))).mp
          (Multiset.mem_toFinset.mp hE)
      simp only [hroot,Complex.ofReal_zero]
  have hp (a : ℂ) :
      2*(if boundarySelected f a then (residueValue f a).re else 0) =
      (if a.im = 0 then |(P f).derivative.eval a.re|⁻¹ else 0)+(residueValue f a).re+v a := by
    rcases lt_trichotomy a.im 0 with hn|he|hp
    · simp [boundarySelected,v,hn,not_lt.mpr hn.le,hn.ne]
    · have hc : (a.re:ℂ) = a := by apply Complex.ext <;> simp [he]
      rw [← hc,residueValue_real]
      simp only [Complex.ofReal_re,Complex.ofReal_im,polynomialImSlope_real,boundarySelected,
        lt_self_iff_false,false_or,true_and,v,if_false,if_true]
      by_cases hd : 0 < (P f).derivative.eval a.re
      · rw [if_pos hd,abs_of_pos hd]; ring
      · rw [if_neg hd,abs_of_nonpos (le_of_not_gt hd),inv_neg]; ring
    · simp [boundarySelected,v,hp,not_lt.mpr hp.le,hp.ne']; ring
  have ht := Finset.sum_congr (s₁ := S) (s₂ := S) rfl (fun a _ => hp a)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hs,hz,add_zero] at ht
  have hrealSum : (∑ a ∈ S, if a.im = 0 then |(P f).derivative.eval a.re|⁻¹ else 0) =
      ∑ E ∈ levelRoots f x, |(P f).derivative.eval E|⁻¹ := by
    rw [← Finset.sum_filter,hreal,Finset.sum_image (fun _ _ _ _ h => Complex.ofReal_injective h)]
    simp only [Complex.ofReal_re]
  rw [hrealSum] at ht
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    mul_zero,sub_zero,zero_mul,Complex.re_sum,Finset.sum_filter,apply_ite,Complex.zero_re]
  norm_num
  change 2*(f.q:ℝ)*(∑ a ∈ S, if boundarySelected f a then (residueValue f a).re else 0) = g f x
  calc
    _ = (f.q:ℝ)*(2*∑ a ∈ S, if boundarySelected f a then (residueValue f a).re else 0) := by ring
    _ = (f.q:ℝ)*(∑ E ∈ levelRoots f x, |(P f).derivative.eval E|⁻¹) := by rw [ht]
    _ = _ := by simp only [g,rootWeight,div_eq_mul_inv,← Finset.mul_sum]

end HarperSquare.EdgeSteps
