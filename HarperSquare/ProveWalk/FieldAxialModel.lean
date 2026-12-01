import HarperSquare.ProveWalk.AxialModelData

/-! Proposition 6.2 and Corollary B.3: specialize the
universal cleared recurrence to a field containing C. This retains
the exact polynomial coefficients before splitting the node roots. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [Algebra ℂ K]

def axialParameterFieldMap (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : AxialParameters →+* K :=
  Localization.awayLift (MvPolynomial.eval₂Hom (algebraMap ℂ K) ![a,b]) axialParameterDenom
    (isUnit_iff_ne_zero.mpr (by
      simpa only [axialParameterDenom,map_mul,MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using mul_ne_zero ha hb))

@[simp] lemma axialParameterFieldMap_map (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (P : AxialParameterRing) :
    axialParameterFieldMap a b ha hb (algebraMap AxialParameterRing AxialParameters P) =
      MvPolynomial.eval₂Hom (algebraMap ℂ K) ![a,b] P := by
  simp only [axialParameterFieldMap,Localization.awayLift,IsLocalization.Away.lift_eq]

@[simp] lemma axialParameterFieldMap_a (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    axialParameterFieldMap a b ha hb (axialModelA : AxialParameters) = a := by
  rw [axialModelA_coe,axialParameterFieldMap_map]
  simp

@[simp] lemma axialParameterFieldMap_b (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    axialParameterFieldMap a b ha hb (axialModelB : AxialParameters) = b := by
  rw [axialModelB_coe,axialParameterFieldMap_map]
  simp

@[simp] lemma axialParameterFieldMap_constant (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    axialParameterFieldMap a b ha hb (axialModelConstant c) = algebraMap ℂ K c := by
  simp [axialModelConstant]

def fieldAxialPair (phases : ℕ → K) (a b : K) : ℕ → K[X] × K[X]
  | 0 => (0,1)
  | 1 => (C a-X,1)
  | n+2 =>
    let old := fieldAxialPair phases a b (n+1)
    let plus := C b*X*old.2+(X-C ((phases (n+1))⁻¹/a))*old.1
    (C b⁻¹*X*old.1+(C a-C (phases (n+1))*X)*plus,plus)

lemma fieldAxialPair_map (phases : ℕ → ℂ) (n : ℕ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (axialModelPair phases n).1.map (axialParameterFieldMap a b ha hb) =
      (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).1 ∧
    (axialModelPair phases n).2.map (axialParameterFieldMap a b ha hb) =
      (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [axialModelPair,fieldAxialPair]
  | one => simp [axialModelPair,fieldAxialPair]
  | more n ih₀ ih₁ =>
    constructor <;> simp [axialModelPair,fieldAxialPair,ih₁.1,ih₁.2,map_units_inv,div_eq_mul_inv]

lemma fieldConstant_ne_zero (c : ℂ) (hc : c ≠ 0) : algebraMap ℂ K c ≠ 0 := by
  intro he
  apply hc
  apply (algebraMap ℂ K).injective
  simpa only [map_zero] using he

lemma fieldAxialPair_degree_data (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hphase : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ cm cp cz : ℂ, cm ≠ 0 ∧ cp ≠ 0 ∧ cz ≠ 0 ∧
      let PQ := fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n
      PQ.1.natDegree = 2*n-1 ∧ PQ.2.natDegree = 2*n-2 ∧
      PQ.1.leadingCoeff = algebraMap ℂ K cm ∧ PQ.2.leadingCoeff = algebraMap ℂ K cp ∧
      PQ.2.eval 0 = algebraMap ℂ K cz ∧ PQ.1.eval 0 = a*algebraMap ℂ K cz := by
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hdm,hdp,hlm,hlp,hzq,hzp⟩ :=
    axialModel_degree_data phases n hn hphase h0
  let φ := axialParameterFieldMap a b ha hb
  have hL₁ : φ (axialModelPair phases n).1.leadingCoeff ≠ 0 := by
    rw [hlm]
    dsimp only [φ]
    rw [axialParameterFieldMap_constant]
    exact fieldConstant_ne_zero (K := K) cm hcm
  have hL₂ : φ (axialModelPair phases n).2.leadingCoeff ≠ 0 := by
    rw [hlp]
    dsimp only [φ]
    rw [axialParameterFieldMap_constant]
    exact fieldConstant_ne_zero (K := K) cp hcp
  have hmap := fieldAxialPair_map phases n a b ha hb
  refine ⟨cm,cp,cz,hcm,hcp,hcz,?_,?_,?_,?_,?_,?_⟩
  · rw [← hmap.1]
    exact (natDegree_map_of_leadingCoeff_ne_zero φ hL₁).trans hdm
  · rw [← hmap.2]
    exact (natDegree_map_of_leadingCoeff_ne_zero φ hL₂).trans hdp
  · rw [← hmap.1,leadingCoeff_map_of_leadingCoeff_ne_zero φ hL₁,hlm]
    exact axialParameterFieldMap_constant a b ha hb cm
  · rw [← hmap.2,leadingCoeff_map_of_leadingCoeff_ne_zero φ hL₂,hlp]
    exact axialParameterFieldMap_constant a b ha hb cp
  · rw [← hmap.2,← coeff_zero_eq_eval_zero,coeff_map,hzq]
    exact axialParameterFieldMap_constant a b ha hb cz
  · rw [← hmap.1,← coeff_zero_eq_eval_zero,coeff_map,hzp,map_mul,
      axialParameterFieldMap_a,axialParameterFieldMap_constant]

def fieldAxialStep (a b η : K) : Mat₂ K := !![b⁻¹,1-η/a;0,1]*!![1,0;a-η⁻¹,b]
def fieldAxialProduct (phases : ℕ → K) (n : ℕ) (a b η : K) : Mat₂ K :=
  ordered (fun j => fieldAxialStep a b (phases j*η)) n

lemma fieldAxialStep_entries (a b η : K) :
    (fieldAxialStep a b η) 0 0 = b⁻¹+(1-η/a)*(a-η⁻¹) ∧
    (fieldAxialStep a b η) 0 1 = (1-η/a)*b ∧
    (fieldAxialStep a b η) 1 0 = a-η⁻¹ ∧
    (fieldAxialStep a b η) 1 1 = b := by
  simp [fieldAxialStep,Matrix.mul_apply,Fin.sum_univ_two]

lemma fieldAxialProduct_det (phases : ℕ → K) (n : ℕ) (a b η : K) (hb : b ≠ 0) :
    (fieldAxialProduct phases n a b η).det = 1 := by
  induction n with
  | zero => simp [fieldAxialProduct,ordered]
  | succ n ih =>
    change (fieldAxialStep a b (phases n*η)*fieldAxialProduct phases n a b η).det = 1
    rw [Matrix.det_mul,ih,mul_one,fieldAxialStep,Matrix.det_mul]
    simp [Matrix.det_fin_two,hb]

lemma fieldAxialPair_transfer (phases : ℕ → K) (n : ℕ) (hn : 1 ≤ n) (h0 : phases 0 = 1)
    (hp : ∀ j, j < n → phases j ≠ 0) (a b η : K) (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0) :
    (fieldAxialPair phases a b n).1.eval η =
      a*η^(n-1)/b*(fieldAxialProduct phases n a b η) 0 1 ∧
    (fieldAxialPair phases a b n).2.eval η =
      η^(n-1)/b*(fieldAxialProduct phases n a b η) 1 1 := by
  revert hn hp
  induction n using Nat.twoStepInduction with
  | zero => intro hn hp; omega
  | one =>
    intro hn hp
    constructor <;>
      simp [fieldAxialPair,fieldAxialProduct,ordered,fieldAxialStep,h0,
        Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp [ha,hb,hη] <;> ring
  | more n ih₀ ih₁ =>
    intro hn hp
    have ih := ih₁ (by omega) (fun j hj => hp j (by omega))
    have hφ := hp (n+1) (by omega)
    have hpow : η^(n+1) = η^n*η := pow_succ η n
    have hP := ih.1
    have hQ := ih.2
    simp only [Nat.add_sub_cancel] at hP hQ
    have hstep : fieldAxialProduct phases (n+2) a b η =
        fieldAxialStep a b (phases (n+1)*η)*fieldAxialProduct phases (n+1) a b η := rfl
    have he := fieldAxialStep_entries a b (phases (n+1)*η)
    have hT01 : (fieldAxialProduct phases (n+2) a b η) 0 1 =
        (b⁻¹+(1-phases (n+1)*η/a)*(a-(phases (n+1)*η)⁻¹))*
          (fieldAxialProduct phases (n+1) a b η) 0 1+
        ((1-phases (n+1)*η/a)*b)*(fieldAxialProduct phases (n+1) a b η) 1 1 := by
      rw [hstep,Matrix.mul_apply,Fin.sum_univ_two,he.1,he.2.1]
    have hT11 : (fieldAxialProduct phases (n+2) a b η) 1 1 =
        (a-(phases (n+1)*η)⁻¹)*(fieldAxialProduct phases (n+1) a b η) 0 1+
        b*(fieldAxialProduct phases (n+1) a b η) 1 1 := by
      rw [hstep,Matrix.mul_apply,Fin.sum_univ_two,he.2.2.1,he.2.2.2]
    constructor <;>
      simp only [fieldAxialPair,eval_add,eval_mul,eval_sub,eval_C,eval_X] <;>
      rw [hP,hQ] <;>
      (first | rw [hT01] | rw [hT11]) <;>
      rw [show n+2-1 = n+1 by omega,pow_succ] <;>
      field_simp [ha,hb,hη,hφ] <;> ring

lemma fieldAxialPair_no_common (phases : ℕ → K) (n : ℕ) (hn : 1 ≤ n) (h0 : phases 0 = 1)
    (hp : ∀ j, j < n → phases j ≠ 0) (a b η : K) (ha : a ≠ 0) (hb : b ≠ 0) (hη : η ≠ 0)
    (hP : (fieldAxialPair phases a b n).1.eval η = 0) :
    (fieldAxialPair phases a b n).2.eval η ≠ 0 := by
  intro hQ
  obtain ⟨hm,hq⟩ := fieldAxialPair_transfer phases n hn h0 hp a b η ha hb hη
  have h01 : (fieldAxialProduct phases n a b η) 0 1 = 0 :=
    (mul_eq_zero.mp (hm.symm.trans hP)).resolve_left
      (div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hη)) hb)
  have h11 : (fieldAxialProduct phases n a b η) 1 1 = 0 :=
    (mul_eq_zero.mp (hq.symm.trans hQ)).resolve_left (div_ne_zero (pow_ne_zero _ hη) hb)
  have hd := fieldAxialProduct_det phases n a b η hb
  simp [Matrix.det_fin_two,h01,h11] at hd

end HarperSquare.ProveWalk
