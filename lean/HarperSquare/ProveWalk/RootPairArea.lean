import HarperSquare.ProveWalk.LogarithmicArea

/-! Finite root-pair exchange in Proposition 6.2, Step 2.
This is the exchange calculation for given analytic root lists; existence of
intermediate lists and the Vieta half-step induction are separate obligations. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace HarperSquare.ProveWalk

lemma areaCoefficient_const_right (a : (ℂ × ℂ) → ℂ) (c : ℂ) (p : ℂ × ℂ) :
    areaCoefficient a (fun _ => c) p = 0 := by
  unfold areaCoefficient
  rw [(hasFDerivAt_const c p).fderiv]
  simp

/-- The logarithmic differential of a product is the sum of the two terms. -/
lemma areaCoefficient_mul_right (a b c : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hb : DifferentiableAt ℂ b p) (hc : DifferentiableAt ℂ c p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) (hc0 : c p ≠ 0) :
    areaCoefficient a (fun s => b s*c s) p =
      areaCoefficient a b p+areaCoefficient a c p := by
  have hprod := hb.hasFDerivAt.mul hc.hasFDerivAt
  change HasFDerivAt (fun s => b s*c s) _ p at hprod
  unfold areaCoefficient
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [ha0, hb0, hc0]
  <;> ring

lemma areaCoefficient_finset_prod_right {ι : Type*} (s : Finset ι)
    (a : (ℂ × ℂ) → ℂ) (b : ι → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha0 : a p ≠ 0) (hb : ∀ i, DifferentiableAt ℂ (b i) p)
    (hb0 : ∀ i, b i p ≠ 0) :
    areaCoefficient a (fun t => ∏ i ∈ s, b i t) p =
      ∑ i ∈ s, areaCoefficient a (b i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [areaCoefficient_const_right]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    rw [areaCoefficient_mul_right a (b i) (fun t => ∏ j ∈ s, b j t) p
      (hb i) (HasFDerivAt.finsetProd (u := s) (fun j _ => (hb j).hasFDerivAt)).differentiableAt
      ha0 (hb0 i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hb0 j)), ih,
      Finset.sum_insert hi]

/-- Each root pair contributes equally in both orders, so the two finite
root-area sums agree. Products have the exact normalizations in Step 2. -/
lemma root_pair_area_exchange (n m : ℕ)
    (a : Fin n → (ℂ × ℂ) → ℂ) (b : Fin m → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : ∀ i, DifferentiableAt ℂ (a i) p)
    (hb : ∀ j, DifferentiableAt ℂ (b j) p)
    (ha0 : ∀ i, a i p ≠ 0) (hb0 : ∀ j, b j p ≠ 0)
    (hba : ∀ i j, b j p-a i p ≠ 0) :
    (∑ i, areaCoefficient (a i) (fun s => ∏ j, (1-a i s/b j s)) p) =
      ∑ j, areaCoefficient (b j) (fun s => ∏ i, (b j s-a i s)) p := by
  classical
  have hquot (i : Fin n) (j : Fin m) :
      DifferentiableAt ℂ (fun s => a i s/b j s) p := by
    have h := ((ha i).hasFDerivAt.mul
      ((hasFDerivAt_inv (hb0 j)).comp p (hb j).hasFDerivAt)).differentiableAt
    change DifferentiableAt ℂ (fun s => a i s*(b j s)⁻¹) p at h
    simpa only [div_eq_mul_inv] using h
  have hfactor : ∀ i j, 1-a i p/b j p ≠ 0 := by
    intro i j
    have heq : 1-a i p/b j p = (b j p-a i p)/b j p := by
      field_simp [hb0 j]
      <;> ring
    rw [heq]
    exact div_ne_zero (hba i j) (hb0 j)
  calc
    _ = ∑ i, ∑ j, areaCoefficient (a i) (fun s => 1-a i s/b j s) p := by
      apply Finset.sum_congr rfl
      intro i _
      exact areaCoefficient_finset_prod_right Finset.univ (a i)
        (fun j s => 1-a i s/b j s) p (ha0 i)
        (fun j => (differentiableAt_const (𝕜 := ℂ) (1:ℂ)).sub (hquot i j))
        (hfactor i)
    _ = ∑ i, ∑ j, areaCoefficient (b j) (fun s => b j s-a i s) p := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact areaCoefficient_root_pair (a i) (b j) p (ha i) (hb j)
        (ha0 i) (hb0 j) (hba i j)
    _ = ∑ j, ∑ i, areaCoefficient (b j) (fun s => b j s-a i s) p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (areaCoefficient_finset_prod_right Finset.univ (b j)
        (fun i s => b j s-a i s) p (hb0 j)
        (fun i => (hb j).sub (ha i)) (fun i => hba i j)).symm

end HarperSquare.ProveWalk
