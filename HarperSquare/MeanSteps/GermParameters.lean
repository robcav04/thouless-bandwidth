import HarperSquare.MeanSteps.GermAlgebra
import HarperSquare.ProveWalk.FieldAxialModel

/-! Identify the literal localized axial coefficients and local root
factorizations with their images in the meromorphic-germ field, §6.2.
The retraction below only chooses representatives away from the local
nonzero parameter neighborhood; all resulting germs are canonical. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.MeanSteps
open ProveWalk

def safeParameter (s : Pair) : {t : Pair // t.1 ≠ 0 ∧ t.2 ≠ 0} := by
  classical
  exact if h : s.1 ≠ 0 ∧ s.2 ≠ 0 then ⟨s,h⟩ else ⟨(1,1),one_ne_zero,one_ne_zero⟩

def globalParameterEval : AxialParameters →+* (Pair → ℂ) where
  toFun := fun r s => axialParameterEval (safeParameter s).val (safeParameter s).property r
  map_zero' := by funext s; exact map_zero _
  map_one' := by funext s; exact map_one _
  map_add' := by intro r t; funext s; exact map_add _ _ _
  map_mul' := by intro r t; funext s; exact map_mul _ _ _

lemma globalParameterEval_unit (r : AxialParameters) (s : Pair)
    (hs : s.1 ≠ 0 ∧ s.2 ≠ 0) : globalParameterEval r s = axialParameterEval s hs r := by
  change axialParameterEval (safeParameter s).val (safeParameter s).property r = _
  simp only [safeParameter,dif_pos hs]

lemma globalParameterEval_analytic (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (r : AxialParameters) :
    AnalyticAt ℂ (globalParameterEval r) p := by
  apply (axialParameterValue_analytic r p hp).congr
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2] with s hs1 hs2
  rw [globalParameterEval_unit r s ⟨hs1,hs2⟩,axialParameterEval_eq_value]

def germParameterMap (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) : AxialParameters →+* AnalyticGerm p where
  toFun := fun r => germ p (globalParameterEval r) (globalParameterEval_analytic p hp r)
  map_zero' := by apply Subtype.ext; apply Germ.coe_eq.mpr; filter_upwards [] with s; exact congrFun (map_zero globalParameterEval) s
  map_one' := by apply Subtype.ext; apply Germ.coe_eq.mpr; filter_upwards [] with s; exact congrFun (map_one globalParameterEval) s
  map_add' := by intro r t; apply Subtype.ext; apply Germ.coe_eq.mpr; filter_upwards [] with s; exact congrFun (map_add globalParameterEval r t) s
  map_mul' := by intro r t; apply Subtype.ext; apply Germ.coe_eq.mpr; filter_upwards [] with s; exact congrFun (map_mul globalParameterEval r t) s

lemma germParameterMap_field (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (algebraMap (AnalyticGerm p) (MeromorphicGerm p)).comp (germParameterMap p hp) =
      axialParameterFieldMap (meromorphic p Prod.fst analyticAt_fst)
        (meromorphic p Prod.snd analyticAt_snd)
        (meromorphic_ne_zero p _ analyticAt_fst hp.1)
        (meromorphic_ne_zero p _ analyticAt_snd hp.2) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers axialParameterDenom)
  apply MvPolynomial.ringHom_ext
  · intro c
    change meromorphic p (globalParameterEval (algebraMap AxialParameterRing AxialParameters (MvPolynomial.C c))) (globalParameterEval_analytic p hp _) = _
    rw [RingHom.comp_apply,axialParameterFieldMap_map]
    simp only [MvPolynomial.eval₂Hom_C]
    rw [← meromorphic_const]
    apply (meromorphic_eq _ _ _ _ _).mpr
    filter_upwards [] with s
    change axialParameterEval (safeParameter s).val (safeParameter s).property
      (algebraMap AxialParameterRing AxialParameters (MvPolynomial.C c)) = c
    rw [axialParameterEval_map]
    simp
  · intro i
    change meromorphic p (globalParameterEval (algebraMap AxialParameterRing AxialParameters (MvPolynomial.X i))) (globalParameterEval_analytic p hp _) = _
    rw [RingHom.comp_apply,axialParameterFieldMap_map]
    fin_cases i
    all_goals
      simp only [MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      apply (meromorphic_eq _ _ _ _ _).mpr
      filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
        continuous_snd.continuousAt.eventually_ne hp.2] with s hs1 hs2
      rw [globalParameterEval_unit _ s ⟨hs1,hs2⟩,axialParameterEval_map]
      simp

lemma factorization_to_germs {ι : Type*} [Fintype ι] (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (P : Polynomial AxialParameters) (c : ℂ)
    (η : ι → Pair → ℂ) (hη : ∀ i, AnalyticAt ℂ (η i) p)
    (hr : ∀ᶠ s in 𝓝 p,
      (P.map globalParameterEval).map (Pi.evalRingHom (fun _ : Pair => ℂ) s) =
        C c*∏ i, (X-C (η i s))) :
    P.map (germParameterMap p hp) =
      C (algebraMap ℂ (AnalyticGerm p) c)*∏ i, (X-C (germ p (η i) (hη i))) := by
  classical
  let S : Polynomial (Pair → ℂ) := C (fun _ => c)*∏ i, (X-C (η i))
  apply Polynomial.map_injective (analyticGermRing p).subtype (fun _ _ h => Subtype.ext h)
  have hleft : (P.map (germParameterMap p hp)).map (analyticGermRing p).subtype =
      (P.map globalParameterEval).map (functionGermHom p) := by
    rw [Polynomial.map_map,Polynomial.map_map]
    rfl
  have hright :
      (C (algebraMap ℂ (AnalyticGerm p) c)*∏ i, (X-C (germ p (η i) (hη i)))).map
        (analyticGermRing p).subtype = S.map (functionGermHom p) := by
    simp only [S,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,
      Polynomial.map_X]
    rfl
  rw [hleft,hright]
  ext i
  simp only [Polynomial.coeff_map]
  apply Germ.coe_eq.mpr
  filter_upwards [hr] with s hs
  have hS : S.map (Pi.evalRingHom (fun _ : Pair => ℂ) s) = C c*∏ i, (X-C (η i s)) := by
    simp only [S,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X]
    rfl
  rw [← hS] at hs
  change (Pi.evalRingHom (fun _ : Pair => ℂ) s) (globalParameterEval (P.coeff i)) =
    (Pi.evalRingHom (fun _ : Pair => ℂ) s) (S.coeff i)
  simpa only [Polynomial.coeff_map] using congrArg (fun Q : Polynomial ℂ => Q.coeff i) hs

def globalPolynomialValue (P : Polynomial AxialParameters) (η : Pair → ℂ) : Pair → ℂ :=
  (P.map globalParameterEval).eval η

lemma globalPolynomialValue_analytic (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (P : Polynomial AxialParameters) (η : Pair → ℂ) (hη : AnalyticAt ℂ η p) :
    AnalyticAt ℂ (globalPolynomialValue P η) p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [globalPolynomialValue,Polynomial.map_add,Polynomial.eval_add,Pi.add_apply] using hP.add hQ
  | monomial k c =>
    simpa only [globalPolynomialValue,Polynomial.map_monomial,Polynomial.eval_monomial,
      Pi.mul_apply,Pi.pow_apply] using (globalParameterEval_analytic p hp c).mul (hη.pow k)

lemma globalPolynomialValue_germ (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (P : Polynomial AxialParameters) (η : Pair → ℂ) (hη : AnalyticAt ℂ η p) :
    germ p (globalPolynomialValue P η) (globalPolynomialValue_analytic p hp P η hη) =
      (P.map (germParameterMap p hp)).eval (germ p η hη) := by
  apply Subtype.ext
  calc
    _ = ((P.map globalParameterEval).map (functionGermHom p)).eval (functionGermHom p η) :=
      (Polynomial.eval_map_apply (p := P.map globalParameterEval) (functionGermHom p) η).symm
    _ = ((P.map (germParameterMap p hp)).map (analyticGermRing p).subtype).eval
        ((analyticGermRing p).subtype (germ p η hη)) := by
      rw [Polynomial.map_map,Polynomial.map_map]
      rfl
    _ = _ := Polynomial.eval_map_apply (p := P.map (germParameterMap p hp))
      (analyticGermRing p).subtype (germ p η hη)

lemma globalPolynomialValue_meromorphic (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (P : Polynomial AxialParameters) (η : Pair → ℂ) (hη : AnalyticAt ℂ η p) :
    meromorphic p (globalPolynomialValue P η) (globalPolynomialValue_analytic p hp P η hη) =
      (P.map (axialParameterFieldMap (meromorphic p Prod.fst analyticAt_fst)
        (meromorphic p Prod.snd analyticAt_snd)
        (meromorphic_ne_zero p _ analyticAt_fst hp.1)
        (meromorphic_ne_zero p _ analyticAt_snd hp.2))).eval (meromorphic p η hη) := by
  have he := congrArg (algebraMap (AnalyticGerm p) (MeromorphicGerm p))
    (globalPolynomialValue_germ p hp P η hη)
  rw [← Polynomial.eval_map_apply (p := P.map (germParameterMap p hp))
      (algebraMap (AnalyticGerm p) (MeromorphicGerm p)) (germ p η hη),
    Polynomial.map_map,germParameterMap_field p hp] at he
  exact he

lemma globalParameterEval_unit_hom (s : Pair) (hs : s.1 ≠ 0 ∧ s.2 ≠ 0) :
    (Pi.evalRingHom (fun _ : Pair => ℂ) s).comp globalParameterEval = axialParameterEval s hs := by
  ext r
  exact globalParameterEval_unit r s hs

lemma globalPolynomialValue_unit (P : Polynomial AxialParameters) (η : Pair → ℂ)
    (s : Pair) (hs : s.1 ≠ 0 ∧ s.2 ≠ 0) :
    globalPolynomialValue P η s = (P.map (axialParameterEval s hs)).eval (η s) := by
  have he := Polynomial.eval_map_apply (p := P.map globalParameterEval)
    (Pi.evalRingHom (fun _ : Pair => ℂ) s) η
  rw [Polynomial.map_map,globalParameterEval_unit_hom s hs] at he
  exact he.symm

end HarperSquare.MeanSteps




