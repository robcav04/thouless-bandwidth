import HarperSquare.Core
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial Finset
namespace HarperSquare.StopProofs

lemma lower_degree_root_sum (p : ℂ[X]) (hp : p.Monic)
    (hc : p.roots.toFinset.card=p.natDegree) (m : ℕ) (hm : m+1<p.natDegree) :
    ∑ z ∈ p.roots.toFinset, z^m/p.derivative.eval z=0 := by
  classical
  have hs : p.Splits := IsAlgClosed.splits p
  have hn : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (hc.trans hs.natDegree_eq_card_roots)
  have hd : ∀ z ∈ p.roots.toFinset,
      p.derivative.eval z=∏ w ∈ p.roots.toFinset.erase z, (z-w) := by
    intro z hz
    rw [hs.eval_root_derivative hp (Multiset.mem_toFinset.mp hz)]
    change _ = ((p.roots.toFinset.erase z).val.map (fun w => z-w)).prod
    rw [Finset.erase_val]
    change _ = ((p.roots.dedup.erase z).map (fun w => z-w)).prod
    rw [hn.dedup]
  have hlag := Lagrange.coeff_eq_sum (s := p.roots.toFinset) (v := id)
    Function.injective_id.injOn (P := (X:ℂ[X])^m) (by
      rw [degree_X_pow, hc]
      exact_mod_cast (show m<p.natDegree by omega))
  have hmne : p.roots.toFinset.card-1≠m := by rw [hc]; omega
  simp only [coeff_X_pow, if_neg hmne, eval_pow, eval_X, id_eq] at hlag
  calc
    _ = ∑ z ∈ p.roots.toFinset, z^m/∏ w ∈ p.roots.toFinset.erase z, (z-w) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hd z hz]
    _ = 0 := hlag.symm

end HarperSquare.StopProofs
