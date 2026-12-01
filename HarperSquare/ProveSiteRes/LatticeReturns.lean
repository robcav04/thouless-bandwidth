import HarperSquare.ProveSiteRes.FourierMoments

noncomputable section
open scoped Topology ENNReal ComplexConjugate LaurentPolynomial
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

def siteImpulse (j : ℤ) : Amplitudes := fun s => if s = (j,0) then 1 else 0

def translated (f : Flux) (r : ℤ) : Module.End ℂ Amplitudes where
  toFun v s := omega f^(r*s.2)*v (s.1+r,s.2)
  map_add' _ _ := by ext s; exact mul_add _ _ _
  map_smul' _ _ := by ext s; exact mul_left_comm _ _ _

/-- A.1 Step 3: magnetic translations commute with H. -/
theorem magnetic_translation_commutes (f : Flux) (r : ℤ) :
    Commute (translated f r) (squareHarper f) := by
  ext v s
  simp only [Module.End.mul_apply,squareHarper,LinearMap.add_apply,translated,
    east,west,north,south,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
  simp only [mul_add,add_mul,zpow_add₀ (omega_ne_zero f),zpow_sub₀ (omega_ne_zero f)]
  have h1 : r*(s.2+1) = r*s.2+r := by ring
  have h2 : r*(s.2-1) = r*s.2-r := by ring
  simp only [h1,h2,zpow_add₀ (omega_ne_zero f),zpow_sub₀ (omega_ne_zero f),
    neg_add_rev,_root_.zpow_neg]
  field_simp [omega_ne_zero f]
  <;> ring_nf

theorem translated_impulse (f : Flux) (r : ℤ) :
    translated f r (siteImpulse r) = siteImpulse 0 := by
  funext s
  dsimp [translated,siteImpulse]
  by_cases hs : s = (0,0)
  · subst s
    simp
  · have hn : (s.1+r,s.2) ≠ (r,0) := by
      intro he
      apply hs
      apply Prod.ext <;> simp_all
    simp [hs,hn]

theorem lattice_diagonal_constant (f : Flux) (r : ℤ) (d : ℕ) :
    ((squareHarper f)^d) (siteImpulse r) (r,0) =
      ((squareHarper f)^d) (siteImpulse 0) (0,0) := by
  have h := (magnetic_translation_commutes f r).pow_right d
  have he := congrFun (congrArg (fun T : Module.End ℂ Amplitudes => T (siteImpulse r)) h.eq) (0,0)
  rw [Module.End.mul_apply,Module.End.mul_apply,translated_impulse] at he
  simpa only [translated,LinearMap.coe_mk,AddHom.coe_mk,mul_zero,zpow_zero,
    one_mul,zero_add] using he

theorem inner_origin_row_action (r : LaurentPolynomial ℂ) (n : ℤ) :
    energyInnerAction r (energyRowShift n (siteImpulse 0)) (0,0) =
      if n = 0 then r.coeff 0 else 0 := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq]
    split_ifs <;> simp [AddMonoidAlgebra.coeff_add]
  | C_mul_T m c =>
    rw [energyInnerAction_monomial,← LaurentPolynomial.single_eq_C_mul_T]
    simp only [LinearMap.smul_apply,energyCellShift,energyRowShift,LinearMap.coe_mk,
      AddHom.coe_mk,zero_add,siteImpulse,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Prod.mk.injEq]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn,hm,eq_comm]

/-- §2: in the lattice representation the constant Laurent coefficient
is precisely the return to the origin. -/
theorem formal_origin_action (r : EnergyLaurent) :
    energyFormalAction r (siteImpulse 0) (0,0) = (r.coeff 0).coeff 0 := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | C_mul_T n c =>
    rw [energyFormalAction_monomial,Module.End.mul_apply,inner_origin_row_action,
      ← LaurentPolynomial.single_eq_C_mul_T]
    by_cases hn : n = 0 <;> simp [hn,-LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

def cellImpulse (f : Flux) (i : Fin f.q) : Fin f.q → Amplitudes :=
  fun j => if j = i then siteImpulse 0 else 0

theorem cell_encode_impulse (f : Flux) (i : Fin f.q) :
    energyCellEncode f (siteImpulse i.val) = cellImpulse f i := by
  funext j s
  have hq : (0:ℤ) < f.q := by exact_mod_cast f.q_pos
  have hi : (0:ℤ) ≤ i.val ∧ (i.val:ℤ) < f.q :=
    ⟨by exact_mod_cast Nat.zero_le i.val,by exact_mod_cast i.isLt⟩
  have hj : (0:ℤ) ≤ j.val ∧ (j.val:ℤ) < f.q :=
    ⟨by exact_mod_cast Nat.zero_le j.val,by exact_mod_cast j.isLt⟩
  have he : ((f.q:ℤ)*s.1+j.val,s.2) = ((i.val:ℤ),0) ↔ j = i ∧ s = (0,0) := by
    constructor
    · intro h
      have h1 : (f.q:ℤ)*s.1+j.val = i.val := congrArg Prod.fst h
      have h2 : s.2 = 0 := congrArg Prod.snd h
      have hs : s.1 = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hn | hn
        · have hh : s.1 ≤ -1 := by omega
          nlinarith [mul_nonneg hq.le (show 0 ≤ -1-s.1 by omega)]
        · have hh : 1 ≤ s.1 := by omega
          nlinarith [mul_nonneg hq.le (show 0 ≤ s.1-1 by omega)]
      have hji : j = i := Fin.ext (by exact_mod_cast (by simpa [hs] using h1))
      exact ⟨hji,Prod.ext hs h2⟩
    · rintro ⟨rfl,rfl⟩
      simp
  dsimp [energyCellEncode,siteImpulse,cellImpulse]
  simp only [he]
  by_cases hji : j = i <;> simp [hji,siteImpulse]

theorem cell_action_impulse (f : Flux)
    (A : Matrix (Fin f.q) (Fin f.q) EnergyLaurent) (i : Fin f.q) :
    energyMatrixAction f A (cellImpulse f i) i (0,0) = ((A i i).coeff 0).coeff 0 := by
  rw [energyMatrixAction_apply]
  have he (j : Fin f.q) : energyFormalAction (A i j) (cellImpulse f i j) =
      if j = i then energyFormalAction (A i j) (siteImpulse 0) else 0 := by
    dsimp [cellImpulse]
    split_ifs <;> simp
  simp_rw [he]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact formal_origin_action _

theorem formal_diagonal_return (f : Flux) (d : ℕ) (i : Fin f.q) :
    ((((energyFormalHarper f)^d) i i).coeff 0).coeff 0 =
      ((squareHarper f)^d) (siteImpulse 0) (0,0) := by
  have h := congrFun (congrFun (energyCell_pow f d (siteImpulse i.val)) i) (0,0)
  rw [cell_encode_impulse,← map_pow,cell_action_impulse] at h
  simp only [energyCellEncode,LinearMap.coe_mk,AddHom.coe_mk,mul_zero,zero_add] at h
  exact h.symm.trans (lattice_diagonal_constant f i.val d)

end HarperSquare.ProveSiteRes

