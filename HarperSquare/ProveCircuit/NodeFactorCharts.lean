import HarperSquare.ProveCircuit.NodePolynomial
import HarperSquare.ProveCircuit.NodeImplicit
import HarperSquare.StopProofs.JointEnumeration
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit

lemma polynomial_factor_of_distinct_roots (P : Polynomial ℂ) (hp : P ≠ 0)
    (n : ℕ) (hn : P.natDegree = n) (z : Fin n → ℂ)
    (hi : Function.Injective z) (hz : ∀ j, P.eval (z j) = 0) :
    P = C P.leadingCoeff * ∏ j, (X-C (z j)) := by
  classical
  let S := Finset.univ.image z
  have hS : S.card = n := by simp [S,Finset.card_image_of_injective _ hi]
  have hs : S.val ≤ P.roots := by
    apply Finset.val_le_iff_val_subset.mpr
    intro r hr
    change r ∈ Finset.univ.image z at hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact (Polynomial.mem_roots hp).mpr (hz j)
  have he : S.val = P.roots := Multiset.eq_of_le_of_card_le hs
    (by change P.roots.card ≤ S.card; rw [hS,← hn]; exact Polynomial.card_roots' P)
  have hc : P.roots.card = P.natDegree := by rw [← he]; exact hS.trans hn.symm
  have hprod : (P.roots.map (X-C ·)).prod = ∏ j, (X-C (z j)) := by
    rw [← he]
    change (∏ r ∈ Finset.univ.image z, (X-C r)) = _
    exact Finset.prod_image (fun a _ b _ h => hi h)
  rw [← hprod]
  exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc).symm

/-- Proposition 6.2: the simple roots of each square-free factor have
analytic local charts. Degree stability and the distinct-root count
recover the full factorisation on a neighbourhood. -/
lemma polynomial_local_charts (A : Polynomial (Point → ℂ)) (p : Point) (n : ℕ)
    (hA : ∀ k ∈ A.support, AnalyticAt ℂ (A.coeff k) p)
    (h0 : A.map (pointEval p) ≠ 0) (hsep : (A.map (pointEval p)).Separable)
    (hdeg : ∀ᶠ s in 𝓝 p, (A.map (pointEval s)).natDegree = n) :
    ∃ η : Fin n → Point → ℂ, (∀ j, AnalyticAt ℂ (η j) p) ∧
      (∀ᶠ s in 𝓝 p, A.map (pointEval s) =
        C (A.map (pointEval s)).leadingCoeff * ∏ j, (X-C (η j s))) := by
  classical
  let P := A.map (pointEval p)
  have hn : P.natDegree = n := hdeg.self_of_nhds
  have hcard : Fintype.card (P.roots.toFinset) = n := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hn
  let e : Fin n ≃ P.roots.toFinset := (Fintype.equivFinOfCardEq hcard).symm
  let c : Fin n → ℂ := fun j => (e j).val
  have hci : Function.Injective c := by
    intro i j h
    exact e.injective (Subtype.ext h)
  have hcr (j : Fin n) : P.eval (c j) = 0 :=
    (Polynomial.mem_roots h0).mp (Multiset.mem_toFinset.mp (e j).property)
  let F : Point × ℂ → ℂ := fun v => A.eval₂ (pointEval v.1) v.2
  have hFa (z : ℂ) : AnalyticAt ℂ F (p,z) := by
    dsimp [F]
    simp only [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
    apply Finset.analyticAt_fun_sum
    intro k hk
    exact ((hA k hk).comp analyticAt_fst).mul (analyticAt_snd.pow k)
  have hex (j : Fin n) : ∃ g : Point → ℂ, g p = c j ∧ AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝 p, (A.map (pointEval s)).eval (g s) = 0 := by
    let d := P.derivative.eval (c j)
    have hd : d ≠ 0 := by
      intro hd
      obtain ⟨B,C,hBC⟩ := hsep
      have he := congrArg (fun Q : Polynomial ℂ => Q.eval (c j)) hBC
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one] at he
      change B.eval (c j)*P.eval (c j)+C.eval (c j)*P.derivative.eval (c j) = 1 at he
      change P.derivative.eval (c j) = 0 at hd
      rw [hcr j,hd,mul_zero,mul_zero,zero_add] at he
      exact zero_ne_one he
    have hD : HasDerivAt (fun z => F (p,z)) d (c j) := by
      simpa only [F,P,Polynomial.eval_map] using P.hasDerivAt (c j)
    obtain ⟨g,hg,hga,hgr,hgu⟩ := complex_analytic_simple_root F p (c j) d (hFa _)
      (by simpa only [F,P,Polynomial.eval_map] using hcr j) hD hd
    refine ⟨g,hg,hga,?_⟩
    simpa only [F,Polynomial.eval_map] using hgr
  choose η hη0 hηa hηr using hex
  have hηi : Function.Injective (fun j => η j p) := by
    intro i j h
    apply hci
    simpa only [hη0] using h
  have hdistinct := StopProofs.eventually_injective_values η p (fun j => (hηa j).continuousAt) hηi
  refine ⟨η,hηa,?_⟩
  filter_upwards [hdeg,hdistinct,eventually_all.mpr hηr] with s hs hi hr
  by_cases hz : A.map (pointEval s) = 0
  · simp only [hz,Polynomial.leadingCoeff_zero,Polynomial.C_0,zero_mul]
  · exact polynomial_factor_of_distinct_roots _ hz n hs (fun j => η j s) hi hr

end HarperSquare.ProveCircuit


