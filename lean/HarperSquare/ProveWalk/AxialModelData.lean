import HarperSquare.MeanSteps.AxialFoundation

/-! Proposition 6.2, Step 1, degree and constant-term
bookkeeping in the universal coefficient ring. This is the same
induction already proved for the actual complex recurrences, retained
before passage to the algebraic splitting field in Corollary B.3. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

lemma axialParameters_ext_zero (r : AxialParameters)
    (hr : ∀ (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0), axialParameterEval p hp r = 0) :
    r = 0 := by
  by_contra hn
  obtain ⟨p,hp⟩ := (axialParameter_nonzero_locus r hn).2.nonempty
  have hz := hr p hp.1
  rw [axialParameterEval_eq_value] at hz
  exact hp.2 hz

lemma axialParameters_ext (r s : AxialParameters)
    (hrs : ∀ (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0),
      axialParameterEval p hp r = axialParameterEval p hp s) : r = s := by
  apply sub_eq_zero.mp
  apply axialParameters_ext_zero
  intro p hp
  rw [map_sub,hrs p hp,sub_self]

lemma axialPolynomial_degree_leading (P : Polynomial AxialParameters) (N : ℕ) (c : ℂ)
    (hc : c ≠ 0)
    (hP : ∀ (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0),
      (P.map (axialParameterEval p hp)).natDegree = N ∧
      (P.map (axialParameterEval p hp)).leadingCoeff = c) :
    P.natDegree = N ∧ P.leadingCoeff = axialModelConstant c := by
  have htop : P.coeff N = axialModelConstant c := by
    apply axialParameters_ext
    intro p hp
    have hh := hP p hp
    rw [axialModelConstant_eval,← coeff_map,← hh.1,coeff_natDegree]
    exact hh.2
  have hnonzero : P.coeff N ≠ 0 := by
    rw [htop]
    intro he
    have hz := congrArg (axialParameterEval (1,1) ⟨one_ne_zero,one_ne_zero⟩) he
    apply hc
    simpa only [axialModelConstant_eval,map_zero] using hz
  have hlo : N ≤ P.natDegree := le_natDegree_of_ne_zero hnonzero
  have hhi : P.natDegree ≤ N := by
    by_contra hh
    have hlt : N < P.natDegree := lt_of_not_ge hh
    have hzero : P.coeff P.natDegree = 0 := by
      apply axialParameters_ext_zero
      intro p hp
      rw [← coeff_map]
      apply coeff_eq_zero_of_natDegree_lt
      rw [(hP p hp).1]
      exact hlt
    have hPzero : P = 0 := Polynomial.leadingCoeff_eq_zero.mp (by simpa using hzero)
    exact hnonzero (by rw [hPzero]; simp)
  have hd := le_antisymm hhi hlo
  exact ⟨hd,by rw [← coeff_natDegree,hd,htop]⟩

lemma axialModel_degree_data (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hphase : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1) :
    ∃ cm cp cz : ℂ, cm ≠ 0 ∧ cp ≠ 0 ∧ cz ≠ 0 ∧
      (axialModelPair phases n).1.natDegree = 2*n-1 ∧
      (axialModelPair phases n).2.natDegree = 2*n-2 ∧
      (axialModelPair phases n).1.leadingCoeff = axialModelConstant cm ∧
      (axialModelPair phases n).2.leadingCoeff = axialModelConstant cp ∧
      (axialModelPair phases n).2.coeff 0 = axialModelConstant cz ∧
      (axialModelPair phases n).1.coeff 0 = (axialModelA : AxialParameters)*axialModelConstant cz := by
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := Preprint.axial_degrees phases n hn hphase h0
  have hm := axialPolynomial_degree_leading (axialModelPair phases n).1 (2*n-1) cm hcm (by
    intro p hp
    rw [(Preprint.axialModelPair_specializes phases n p hp).1]
    exact ⟨(hd p.1 p.2 hp.1 hp.2).1,(hd p.1 p.2 hp.1 hp.2).2.2.1⟩)
  have hp := axialPolynomial_degree_leading (axialModelPair phases n).2 (2*n-2) cp hcp (by
    intro p hp
    rw [(Preprint.axialModelPair_specializes phases n p hp).2]
    exact ⟨(hd p.1 p.2 hp.1 hp.2).2.1,(hd p.1 p.2 hp.1 hp.2).2.2.2.1⟩)
  refine ⟨cm,cp,cz,hcm,hcp,hcz,hm.1,hp.1,hm.2,hp.2,?_,?_⟩
  · apply axialParameters_ext
    intro p hp
    rw [axialModelConstant_eval,← coeff_map,
      (Preprint.axialModelPair_specializes phases n p hp).2,coeff_zero_eq_eval_zero]
    exact (hd p.1 p.2 hp.1 hp.2).2.2.2.2.1
  · apply axialParameters_ext
    intro p hp
    rw [map_mul,axialModelA_eval,axialModelConstant_eval,← coeff_map,
      (Preprint.axialModelPair_specializes phases n p hp).1,coeff_zero_eq_eval_zero]
    exact (hd p.1 p.2 hp.1 hp.2).2.2.2.2.2.1

end HarperSquare.ProveWalk
