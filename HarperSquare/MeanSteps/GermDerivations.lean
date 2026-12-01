import HarperSquare.MeanSteps.AnalyticGerms
import HarperSquare.MeanSteps.FractionDerivation

/-! Coordinate derivations and evaluation on local analytic germs for
Proposition 6.2's rational continuation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.MeanSteps

def germPartial (p v : Pair) : FunctionGerm p → FunctionGerm p :=
  Germ.map' (fun f s => fderiv ℂ f s v) (by
    intro f g h
    filter_upwards [eventually_eventually_nhds.mpr h] with s hs
    have hs' : f =ᶠ[𝓝 s] g := hs
    rw [hs'.fderiv_eq])

lemma partial_analytic (p v : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun s => fderiv ℂ f s v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

def analyticPartial (p v : Pair) (g : AnalyticGerm p) : AnalyticGerm p :=
  ⟨germPartial p v g.val, by
    obtain ⟨f,hf,he⟩ := g.property
    exact ⟨_, partial_analytic p v f hf, by rw [← he]; rfl⟩⟩

def analyticDerivation (p v : Pair) : Derivation ℤ (AnalyticGerm p) (AnalyticGerm p) :=
  Derivation.mk' ({
    toFun := analyticPartial p v
    map_zero' := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact Filter.Eventually.of_forall (fun s => by simp [germPartial])
    map_add' := by
      rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with s hs ht
      change fderiv ℂ (fun s => f s+g s) s v = fderiv ℂ f s v+fderiv ℂ g s v
      have hd := hs.differentiableAt.hasFDerivAt.add ht.differentiableAt.hasFDerivAt
      change HasFDerivAt (fun t => f t+g t) _ s at hd
      rw [hd.fderiv]
      rfl
    } : AnalyticGerm p →+ AnalyticGerm p).toIntLinearMap (by
      rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with s hs ht
      change fderiv ℂ (fun s => f s*g s) s v = f s*fderiv ℂ g s v+g s*fderiv ℂ f s v
      have hd := hs.differentiableAt.hasFDerivAt.mul ht.differentiableAt.hasFDerivAt
      change HasFDerivAt (fun t => f t*g t) _ s at hd
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      )

def germConstant (p : Pair) : ℂ →+* AnalyticGerm p where
  toFun := fun c => germ p (fun _ => c) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

instance germAlgebra (p : Pair) : Algebra ℂ (AnalyticGerm p) := (germConstant p).toAlgebra

/-- A germ is evaluated only when its representative is analytic;
meromorphic identities are first cleared back into this ring. -/
def germEval (p : Pair) : AnalyticGerm p →+* ℂ where
  toFun := fun g => Germ.liftOn g.val (fun f => f p) (fun _ _ h => h.eq_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩; rfl
  map_mul' := by rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩; rfl

@[simp] lemma germEval_germ (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) :
    germEval p (germ p f hf) = f p := rfl

abbrev MeromorphicGerm (p : Pair) := FractionRing (AnalyticGerm p)

instance (priority := high) meromorphicIntAlgebra (p : Pair) : Algebra ℤ (MeromorphicGerm p) :=
  Ring.toIntAlgebra _

instance meromorphicGermCharZero (p : Pair) : CharZero (MeromorphicGerm p) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MeromorphicGerm p)).injective

def meromorphic (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) : MeromorphicGerm p :=
  algebraMap (AnalyticGerm p) (MeromorphicGerm p) (germ p f hf)

def coordinateDerivative (p v : Pair) : Derivation ℤ (MeromorphicGerm p) (MeromorphicGerm p) :=
  fractionDerivation (K := MeromorphicGerm p) (analyticDerivation p v)

lemma coordinateDerivative_meromorphic (p v : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) :
    coordinateDerivative p v (meromorphic p f hf) =
      meromorphic p (fun s => fderiv ℂ f s v) (partial_analytic p v f hf) :=
  fractionDerivation_map (K := MeromorphicGerm p) (analyticDerivation p v) (germ p f hf)

lemma coordinateDerivative_constant (p v : Pair) (c : ℂ) :
    coordinateDerivative p v (algebraMap ℂ (MeromorphicGerm p) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ (AnalyticGerm p) (MeromorphicGerm p)]
  change coordinateDerivative p v (meromorphic p (fun _ => c) analyticAt_const) = 0
  rw [coordinateDerivative_meromorphic]
  have he : germ p (fun s => fderiv ℂ (fun _ : Pair => c) s v)
      (partial_analytic p v (fun _ => c) analyticAt_const) = 0 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun s => by simp)
  exact (congrArg (algebraMap (AnalyticGerm p) (MeromorphicGerm p)) he).trans (map_zero _)

end HarperSquare.MeanSteps
