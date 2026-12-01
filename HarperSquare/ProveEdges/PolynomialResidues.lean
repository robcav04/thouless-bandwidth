import HarperSquare.EdgeSteps.Rolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import HarperSquare.StopProofs.RootSums

noncomputable section
open Polynomial Finset
namespace HarperSquare.ProveEdges

def complexLevel (f : Flux) (z : ℂ) : ℂ[X] := (P f).map Complex.ofRealHom-C (4*z)

lemma complexLevel_degree (f : Flux) (z : ℂ) : (complexLevel f z).natDegree = f.q := by
  rw [complexLevel, natDegree_sub_C, natDegree_map_eq_of_injective Complex.ofReal_injective,
    (prop1_polynomial f).2.1]

lemma complexLevel_ne_zero (f : Flux) (z : ℂ) : complexLevel f z ≠ 0 := by
  intro hz
  have hh := complexLevel_degree f z
  rw [hz, natDegree_zero] at hh
  have := f.q_pos
  omega

lemma complexLevel_monic (f : Flux) (z : ℂ) : (complexLevel f z).Monic := by
  have hp : ((P f).map Complex.ofRealHom).Monic := (prop1_polynomial f).1.map _
  have hd : 0 < ((P f).map Complex.ofRealHom).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, (prop1_polynomial f).2.1]
    exact f.q_pos
  change (complexLevel f z).leadingCoeff = 1
  rw [complexLevel, leadingCoeff_sub_of_degree_lt ((degree_C_le).trans_lt hd), hp.leadingCoeff]

lemma complexLevel_no_real_root (f : Flux) (z : ℂ) (hz : z.im ≠ 0) (E : ℝ) :
    (complexLevel f z).eval (E:ℂ) ≠ 0 := by
  intro he
  have hr : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom E
  simp only [complexLevel, eval_sub, eval_C, hr] at he
  have hi := congrArg Complex.im he
  simp at hi
  exact hz (by linarith)

/-- Rolle's exhaustion of P' in Lemma 2.2 implies that every complex
critical energy is real; an upper level therefore has only simple roots. -/
lemma complexLevel_simple (f : Flux) (z : ℂ) (hz : z.im ≠ 0) (w : ℂ)
    (hw : (complexLevel f z).eval w = 0) : (complexLevel f z).derivative.eval w ≠ 0 := by
  intro hd
  obtain ⟨_, _, _, _, _, _, _, hsplit⟩ := EdgeSteps.rolle_count f
  have hpd : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [(prop1_polynomial f).2.1]
    exact f.q_pos.ne')
  have hroot : ((P f).derivative.map Complex.ofRealHom).IsRoot w := by
    change ((P f).derivative.map Complex.ofRealHom).eval w = 0
    simpa only [complexLevel, derivative_sub, derivative_map, derivative_C, sub_zero] using hd
  obtain ⟨E, hE⟩ := hsplit.mem_range_of_isRoot hpd hroot
  rw [← hE] at hw
  exact complexLevel_no_real_root f z hz E hw

lemma complexLevel_separable (f : Flux) (z : ℂ) (hz : z.im ≠ 0) :
    (complexLevel f z).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ _ _).mpr
  intro w
  by_cases hw : (complexLevel f z).eval w = 0
  · right
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using complexLevel_simple f z hz w hw
  · left
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hw

lemma nodal_of_simple_split (p : ℂ[X]) (hm : p.Monic) (hs : p.Splits) (hsep : p.Separable) :
    Lagrange.nodal p.roots.toFinset id = p := by
  classical
  calc
    _ = (p.roots.map (fun a => X-C a)).prod := by
      simp only [Lagrange.nodal, id_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
    _ = p := (hs.eq_prod_roots_of_monic hm).symm

lemma simple_roots_card (p : ℂ[X]) (hs : p.Splits) (hsep : p.Separable) :
    p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), hs.natDegree_eq_card_roots]

/-- The simple-residue partial fractions used when closing the upper
energy contour in Proposition 2.3, Step 1. -/
lemma simple_partial_fractions (p : ℂ[X]) (hm : p.Monic) (hs : p.Splits)
    (hsep : p.Separable) (hn : 0 < p.natDegree) (w : ℂ) (hw : p.eval w ≠ 0) :
    (p.eval w)⁻¹ = ∑ a ∈ p.roots.toFinset, (p.derivative.eval a)⁻¹*(w-a)⁻¹ := by
  classical
  let s := p.roots.toFinset
  have hnonempty : s.Nonempty := by
    apply Finset.card_pos.mp
    rw [simple_roots_card p hs hsep]
    exact hn
  have hnodal : Lagrange.nodal s id = p := nodal_of_simple_split p hm hs hsep
  have hnot (a : ℂ) (ha : a ∈ s) : w ≠ id a := by
    intro he
    apply hw
    rw [he]
    exact (Polynomial.mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ha)
  have hh := Lagrange.eval_interpolate_not_at_node (s := s) (v := id) (1 : ℂ → ℂ) hnot
  rw [Lagrange.interpolate_one Function.injective_id.injOn hnonempty, eval_one, hnodal] at hh
  simp only [Pi.one_apply] at hh
  have hsum : (∑ a ∈ s, Lagrange.nodalWeight s id a*(w-id a)⁻¹*1) =
      ∑ a ∈ s, (p.derivative.eval a)⁻¹*(w-a)⁻¹ := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal ha, hnodal]
    simp
  rw [hsum] at hh
  have he := congrArg (fun c : ℂ => (p.eval w)⁻¹*c) hh
  simpa only [mul_one, ← mul_assoc, inv_mul_cancel₀ hw, one_mul] using he

/-- The vanishing sum of all residues for degree greater than one in
Proposition 2.3, Step 1. It is the highest Lagrange coefficient of 1. -/
lemma simple_residues_sum_zero (p : ℂ[X]) (hm : p.Monic) (hs : p.Splits)
    (hsep : p.Separable) (hn : 1 < p.natDegree) :
    ∑ a ∈ p.roots.toFinset, (p.derivative.eval a)⁻¹ = 0 := by
  have hh := StopProofs.lower_degree_root_sum p hm (simple_roots_card p hs hsep) 0 (by omega)
  simpa only [pow_zero, one_div] using hh

end HarperSquare.ProveEdges
