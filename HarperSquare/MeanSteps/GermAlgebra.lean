import HarperSquare.MeanSteps.GermDerivations
import HarperSquare.ProveWalk.AreaContinuation
import HarperSquare.ProveWalk.DisplacedMonomialPrimitive

/-! Evaluation of the algebraic logarithmic two-form on analytic
charts in Proposition 6.2. Inverses are taken only for germs whose
values are nonzero. This identifies the rational identity with the
printed analytic expressions, including repeated roots. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.MeanSteps

lemma meromorphic_injective (p : Pair) :
    Function.Injective (algebraMap (AnalyticGerm p) (MeromorphicGerm p)) :=
  IsFractionRing.injective _ _

lemma meromorphic_eq (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    meromorphic p f hf = meromorphic p g hg ↔ f =ᶠ[𝓝 p] g := by
  rw [meromorphic,meromorphic,(meromorphic_injective p).eq_iff,germ_eq]

lemma meromorphic_ne_zero (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p)
    (h0 : f p ≠ 0) : meromorphic p f hf ≠ 0 := by
  intro h
  have hg : germ p f hf = 0 := (meromorphic_injective p) (by simpa only [meromorphic,map_zero] using h)
  exact h0 (congrArg (germEval p) hg)

@[simp] lemma meromorphic_const (p : Pair) (c : ℂ) :
    meromorphic p (fun _ => c) analyticAt_const = algebraMap ℂ (MeromorphicGerm p) c :=
  (IsScalarTower.algebraMap_apply ℂ (AnalyticGerm p) (MeromorphicGerm p) c).symm

lemma meromorphic_sub (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    meromorphic p (fun s => f s-g s) (hf.sub hg) = meromorphic p f hf-meromorphic p g hg :=
  map_sub (algebraMap (AnalyticGerm p) (MeromorphicGerm p)) (germ p f hf) (germ p g hg)

lemma meromorphic_mul (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    meromorphic p (fun s => f s*g s) (hf.mul hg) = meromorphic p f hf*meromorphic p g hg :=
  map_mul (algebraMap (AnalyticGerm p) (MeromorphicGerm p)) (germ p f hf) (germ p g hg)

lemma meromorphic_inv (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) (h0 : f p ≠ 0) :
    meromorphic p (fun s => (f s)⁻¹) (hf.inv h0) = (meromorphic p f hf)⁻¹ := by
  apply mul_right_cancel₀ (meromorphic_ne_zero p f hf h0)
  rw [inv_mul_cancel₀ (meromorphic_ne_zero p f hf h0)]
  have hm := meromorphic_mul p (fun s => (f s)⁻¹) f (hf.inv h0) hf
  rw [← hm]
  calc
    _ = meromorphic p (fun _ => (1:ℂ)) analyticAt_const := by
      apply (meromorphic_eq _ _ _ _ _).mpr
      filter_upwards [hf.continuousAt.eventually_ne h0] with s hs
      exact inv_mul_cancel₀ hs
    _ = 1 := by rw [meromorphic_const,map_one]

lemma meromorphic_div (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (h0 : g p ≠ 0) :
    meromorphic p (fun s => f s/g s) (hf.div hg h0) = meromorphic p f hf/meromorphic p g hg := by
  change meromorphic p (fun s => f s*(g s)⁻¹) _ = _
  rw [meromorphic_mul p f (fun s => (g s)⁻¹) hf (hg.inv h0),
    meromorphic_inv p g hg h0,div_eq_mul_inv]

lemma meromorphic_pow (p : Pair) (f : Pair → ℂ) (hf : AnalyticAt ℂ f p) (k : ℕ) :
    meromorphic p (fun s => f s^k) (hf.pow k) = meromorphic p f hf^k := by
  change algebraMap (AnalyticGerm p) (MeromorphicGerm p) ((germ p f hf)^k) = _
  exact map_pow _ _ _

lemma meromorphic_area (p : Pair) (f g : Pair → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (hf0 : f p ≠ 0) (hg0 : g p ≠ 0) :
    meromorphic p (ProveWalk.areaCoefficient f g)
      (ProveWalk.areaCoefficient_analytic f g p hf hg hf0 hg0) =
    ProveWalk.algebraicLogArea (coordinateDerivative p (1,0)) (coordinateDerivative p (0,1))
      (meromorphic p f hf) (meromorphic p g hg) := by
  have hf1 := partial_analytic p (1,0) f hf
  have hf2 := partial_analytic p (0,1) f hf
  have hg1 := partial_analytic p (1,0) g hg
  have hg2 := partial_analytic p (0,1) g hg
  have hdiv := meromorphic_div p
    (fun s => fderiv ℂ f s (1,0)*fderiv ℂ g s (0,1)-fderiv ℂ f s (0,1)*fderiv ℂ g s (1,0))
    (fun s => f s*g s) ((hf1.mul hg2).sub (hf2.mul hg1)) (hf.mul hg) (mul_ne_zero hf0 hg0)
  calc
    _ = meromorphic p
        (fun s => fderiv ℂ f s (1,0)*fderiv ℂ g s (0,1)-fderiv ℂ f s (0,1)*fderiv ℂ g s (1,0))
        ((hf1.mul hg2).sub (hf2.mul hg1)) / meromorphic p (fun s => f s*g s) (hf.mul hg) := hdiv
    _ = _ := by
      rw [meromorphic_sub p
        (fun s => fderiv ℂ f s (1,0)*fderiv ℂ g s (0,1))
        (fun s => fderiv ℂ f s (0,1)*fderiv ℂ g s (1,0)) (hf1.mul hg2) (hf2.mul hg1),
        meromorphic_mul p (fun s => fderiv ℂ f s (1,0)) (fun s => fderiv ℂ g s (0,1)) hf1 hg2,
        meromorphic_mul p (fun s => fderiv ℂ f s (0,1)) (fun s => fderiv ℂ g s (1,0)) hf2 hg1,
        meromorphic_mul p f g hf hg]
      simp only [ProveWalk.algebraicLogArea,coordinateDerivative_meromorphic]
      ring

def functionGermHom (p : Pair) : (Pair → ℂ) →+* FunctionGerm p where
  toFun := fun f => f
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

lemma meromorphic_sum {ι : Type*} [Fintype ι] (p : Pair) (f : ι → Pair → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) :
    meromorphic p (fun s => ∑ i, f i s) (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hf i)) =
      ∑ i, meromorphic p (f i) (hf i) := by
  classical
  have hs : germ p (fun s => ∑ i, f i s) (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hf i)) =
      ∑ i, germ p (f i) (hf i) := by
    apply Subtype.ext
    change functionGermHom p (fun s => ∑ i, f i s) =
      (analyticGermRing p).subtype (∑ i, germ p (f i) (hf i))
    rw [map_sum]
    change functionGermHom p (fun s => ∑ i, f i s) = ∑ i, functionGermHom p (f i)
    have hfun : (fun s => ∑ i, f i s) = ∑ i, f i := by funext s; simp
    rw [hfun,map_sum]
  unfold meromorphic
  rw [hs,map_sum]

end HarperSquare.MeanSteps
