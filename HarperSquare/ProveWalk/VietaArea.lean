import HarperSquare.ProveWalk.RootPairArea

/-! Vieta's root-product differential in Proposition 6.2, Step 1.
Roots are indexed with multiplicity. All differentials are genuine Frechet
derivatives; the factorization is only required in a neighbourhood. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace HarperSquare.ProveWalk

lemma areaCoefficient_skew (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) :
    areaCoefficient a b p = -areaCoefficient b a p := by
  unfold areaCoefficient
  rw [mul_comm (b p) (a p)]
  ring

lemma areaCoefficient_const_left (b : (ℂ × ℂ) → ℂ) (c : ℂ) (p : ℂ × ℂ) :
    areaCoefficient (fun _ => c) b p = 0 := by
  rw [areaCoefficient_skew, areaCoefficient_const_right, neg_zero]

lemma areaCoefficient_const_mul_left (a b : (ℂ × ℂ) → ℂ) (c : ℂ) (p : ℂ × ℂ)
    (ha : DifferentiableAt ℂ a p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) (hc : c ≠ 0) :
    areaCoefficient (fun s => c*a s) b p = areaCoefficient a b p := by
  calc
    _ = -areaCoefficient b (fun s => c*a s) p := areaCoefficient_skew _ _ _
    _ = -(0+areaCoefficient b a p) := by
      rw [areaCoefficient_mul_right b (fun _ => c) a p
        (hasFDerivAt_const c p).differentiableAt ha hb0 hc ha0,
        areaCoefficient_const_right]
    _ = _ := by rw [areaCoefficient_skew b a p]; ring

lemma areaCoefficient_const_mul_right (a b : (ℂ × ℂ) → ℂ) (c : ℂ) (p : ℂ × ℂ)
    (hb : DifferentiableAt ℂ b p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) (hc : c ≠ 0) :
    areaCoefficient a (fun s => c*b s) p = areaCoefficient a b p := by
  calc
    _ = -areaCoefficient (fun s => c*b s) a p := areaCoefficient_skew _ _ _
    _ = -areaCoefficient b a p :=
      congrArg Neg.neg (areaCoefficient_const_mul_left b a c p hb hb0 ha0 hc)
    _ = _ := by rw [areaCoefficient_skew b a p]; ring

lemma areaCoefficient_finset_prod_left {ι : Type*} (s : Finset ι)
    (a : ι → (ℂ × ℂ) → ℂ) (b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : ∀ i, DifferentiableAt ℂ (a i) p) (ha0 : ∀ i, a i p ≠ 0)
    (hb0 : b p ≠ 0) :
    areaCoefficient (fun t => ∏ i ∈ s, a i t) b p =
      ∑ i ∈ s, areaCoefficient (a i) b p := by
  classical
  calc
    _ = -areaCoefficient b (fun t => ∏ i ∈ s, a i t) p := areaCoefficient_skew _ _ _
    _ = -(∑ i ∈ s, areaCoefficient b (a i) p) := by
      rw [areaCoefficient_finset_prod_right s b a p hb0 ha ha0]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (areaCoefficient_skew (a i) b p).symm

/-- Evaluating the factored polynomial at zero gives Vieta with multiplicity. -/
lemma factored_eval_zero (n : ℕ) (P : Polynomial ℂ) (c : ℂ) (η : Fin n → ℂ)
    (hP : P = C c*∏ j, (X-C (η j))) :
    P.eval 0 = c*((-1:ℂ)^n*∏ j, η j) := by
  rw [hP]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- The forward polynomial in Step 2 is factored from its constant term.
This normalization is valid also for repeated roots. -/
lemma normalized_factored_eval (n : ℕ) (P : Polynomial ℂ) (c : ℂ) (η : Fin n → ℂ)
    (hP : P = C c*∏ j, (X-C (η j))) (hη : ∀ j, η j ≠ 0) (x : ℂ) :
    P.eval x = P.eval 0*∏ j, (1-x/η j) := by
  classical
  have hden : (∏ j, -η j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => neg_ne_zero.mpr (hη j))
  have hprod : (∏ j, (1-x/η j)) = (∏ j, (x-η j))/(∏ j, -η j) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp [hη j]
    <;> ring
  simp only [hP, eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub]
  rw [hprod]
  field_simp [hden]

/-- Fixed leading coefficient and constant term cZero*a give a constant
multiple of a for the product of the root charts. -/
lemma local_vieta_product (n : ℕ) (P : (ℂ × ℂ) → Polynomial ℂ)
    (a : (ℂ × ℂ) → ℂ) (η : Fin n → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (cLead cZero : ℂ) (hLead : cLead ≠ 0)
    (hP : ∀ᶠ s in 𝓝 p, P s = C cLead*∏ j, (X-C (η j s)))
    (hZero : ∀ᶠ s in 𝓝 p, (P s).eval 0 = a s*cZero) :
    (fun s => ∏ j, η j s) =ᶠ[𝓝 p]
      (fun s => (cZero/(cLead*(-1:ℂ)^n))*a s) := by
  filter_upwards [hP, hZero] with s hs hzs
  have hv := factored_eval_zero n (P s) cLead (fun j => η j s) hs
  rw [hzs] at hv
  have heq : (∏ j, η j s) = (a s*cZero)/(cLead*(-1:ℂ)^n) := by
    apply (eq_div_iff (mul_ne_zero hLead (pow_ne_zero _ (by norm_num)))).mpr
    linear_combination -hv
  rw [heq]
  ring

/-- Proposition 6.2, Step 1: summing root logarithmic differentials replaces
them by d log(a); wedging with d log(b) gives the half-step area increment. -/
lemma local_vieta_area (n : ℕ) (P : (ℂ × ℂ) → Polynomial ℂ)
    (a b : (ℂ × ℂ) → ℂ) (η : Fin n → (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (cLead cZero : ℂ) (hLead : cLead ≠ 0) (hZero : cZero ≠ 0)
    (ha : DifferentiableAt ℂ a p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0)
    (hη : ∀ j, DifferentiableAt ℂ (η j) p ∧ η j p ≠ 0)
    (hP : ∀ᶠ s in 𝓝 p, P s = C cLead*∏ j, (X-C (η j s)))
    (hConstant : ∀ᶠ s in 𝓝 p, (P s).eval 0 = a s*cZero) :
    (∑ j, areaCoefficient (η j) b p) = areaCoefficient a b p := by
  have hv := local_vieta_product n P a η p cLead cZero hLead hP hConstant
  calc
    _ = areaCoefficient (fun s => ∏ j, η j s) b p :=
      (areaCoefficient_finset_prod_left Finset.univ η b p
        (fun j => (hη j).1) (fun j => (hη j).2) hb0).symm
    _ = areaCoefficient (fun s => (cZero/(cLead*(-1:ℂ)^n))*a s) b p :=
      areaCoefficient_congr _ _ b b p hv Filter.EventuallyEq.rfl
    _ = _ := areaCoefficient_const_mul_left a b _ p ha ha0 hb0
      (div_ne_zero hZero (mul_ne_zero hLead (pow_ne_zero _ (by norm_num))))

end HarperSquare.ProveWalk
