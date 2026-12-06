import HarperSquare.ProveWalk.VietaArea

/-! Proposition 6.2, Step 2, for the actual evaluated polynomials.
The backward factor has fixed leading coefficient; the forward factor is
normalized using its fixed constant term. Local factorizations retain
multiplicity. This lemma does not assume distinct roots within either list. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

lemma factored_root_area_exchange (n m : ℕ) (P Q : (ℂ × ℂ) → Polynomial ℂ)
    (a : Fin n → (ℂ × ℂ) → ℂ) (b : Fin m → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (cLead cZero : ℂ) (hLead : cLead ≠ 0) (hZero : cZero ≠ 0)
    (ha : ∀ i, DifferentiableAt ℂ (a i) p ∧ a i p ≠ 0)
    (hb : ∀ j, DifferentiableAt ℂ (b j) p ∧ b j p ≠ 0)
    (hcross : ∀ i j, b j p-a i p ≠ 0)
    (hP : ∀ᶠ s in 𝓝 p, P s = C cLead*∏ i, (X-C (a i s)))
    (hQ : ∀ᶠ s in 𝓝 p, Q s = C (Q s).leadingCoeff*∏ j, (X-C (b j s)))
    (hConstant : ∀ᶠ s in 𝓝 p, (Q s).eval 0 = cZero) :
    (∑ i, areaCoefficient (a i) (fun s => (Q s).eval (a i s)) p) =
      ∑ j, areaCoefficient (b j) (fun s => (P s).eval (b j s)) p := by
  classical
  have hunits : ∀ᶠ s in 𝓝 p, ∀ j, b j s ≠ 0 :=
    Filter.eventually_all.mpr (fun j => (hb j).1.continuousAt.eventually_ne (hb j).2)
  have hratio (i : Fin n) (j : Fin m) :
      DifferentiableAt ℂ (fun s => 1-a i s/b j s) p := by
    have h := (ha i).1.hasFDerivAt.mul
      ((hasFDerivAt_inv (hb j).2).comp p (hb j).1.hasFDerivAt)
    change HasFDerivAt (fun s => a i s*(b j s)⁻¹) _ p at h
    have hh := (hasFDerivAt_const (1:ℂ) p).sub h
    change HasFDerivAt (fun s => 1-a i s*(b j s)⁻¹) _ p at hh
    simpa only [div_eq_mul_inv] using hh.differentiableAt
  have hratio0 (i : Fin n) (j : Fin m) : 1-a i p/b j p ≠ 0 := by
    have heq : 1-a i p/b j p = (b j p-a i p)/b j p := by
      field_simp [(hb j).2]
      <;> ring
    rw [heq]
    exact div_ne_zero (hcross i j) (hb j).2
  have hQeval (i : Fin n) : (fun s => (Q s).eval (a i s)) =ᶠ[𝓝 p]
      (fun s => cZero*∏ j, (1-a i s/b j s)) := by
    filter_upwards [hQ, hConstant, hunits] with s hqs hcs hus
    have he := normalized_factored_eval m (Q s) (Q s).leadingCoeff
      (fun j => b j s) hqs hus (a i s)
    simpa only [hcs] using he
  have hPeval (j : Fin m) : (fun s => (P s).eval (b j s)) =ᶠ[𝓝 p]
      (fun s => cLead*∏ i, (b j s-a i s)) := by
    filter_upwards [hP] with s hps
    rw [hps]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  calc
    _ = ∑ i, areaCoefficient (a i) (fun s => ∏ j, (1-a i s/b j s)) p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [areaCoefficient_congr (a i) (a i) _ _ p Filter.EventuallyEq.rfl (hQeval i)]
      exact areaCoefficient_const_mul_right (a i) (fun s => ∏ j, (1-a i s/b j s))
        cZero p (HasFDerivAt.finsetProd (u := Finset.univ)
          (fun j _ => (hratio i j).hasFDerivAt)).differentiableAt (ha i).2
        (Finset.prod_ne_zero_iff.mpr (fun j _ => hratio0 i j)) hZero
    _ = ∑ j, areaCoefficient (b j) (fun s => ∏ i, (b j s-a i s)) p :=
      root_pair_area_exchange n m a b p (fun i => (ha i).1) (fun j => (hb j).1)
        (fun i => (ha i).2) (fun j => (hb j).2) hcross
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      symm
      rw [areaCoefficient_congr (b j) (b j) _ _ p Filter.EventuallyEq.rfl (hPeval j)]
      exact areaCoefficient_const_mul_right (b j) (fun s => ∏ i, (b j s-a i s))
        cLead p (HasFDerivAt.finsetProd (u := Finset.univ)
          (fun i _ => ((hb j).1.sub (ha i).1).hasFDerivAt)).differentiableAt (hb j).2
        (Finset.prod_ne_zero_iff.mpr (fun i _ => hcross i j)) hLead

end HarperSquare.ProveWalk
