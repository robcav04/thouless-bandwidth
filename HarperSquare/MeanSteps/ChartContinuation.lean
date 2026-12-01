import HarperSquare.MeanSteps.ChartFieldIdentity
import HarperSquare.MeanSteps.GermParameters

/-! Proposition 6.2, Step 3, continuation and evaluation. The complete
multiset root sum descends by symmetry and implicit differentiation;
the algebraic half-step identity is then evaluated on analytic charts.
Equality of germs gives evaluation at the specified point directly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.MeanSteps
open ProveWalk

lemma chart_area_from_rational (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (p : Pair) (hp₀ : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η gain : Fin (2*n-1) → Pair → ℂ)
    (hη : ∀ i, AnalyticAt ℂ (η i) p ∧ η i p ≠ 0)
    (hgain : ∀ i, AnalyticAt ℂ (gain i) p ∧ gain i p ≠ 0)
    (c : ℂ) (hc : c ≠ 0)
    (hr : ∀ᶠ s in 𝓝 p,
      ((axialModelPair phases n).1.map globalParameterEval).map
        (Pi.evalRingHom (fun _ : Pair => ℂ) s) = C c*∏ i, (X-C (η i s)))
    (hg : ∀ i, gain i =ᶠ[𝓝 p] (fun s =>
      s.2*globalPolynomialValue (axialModelPair phases n).2 (η i) s/(η i s)^(n-1))) :
    (∑ i, areaCoefficient (η i) (gain i) p) =
      (n:ℂ)*areaCoefficient Prod.fst Prod.snd p := by
  classical
  let K := MeromorphicGerm p
  let a : K := meromorphic p Prod.fst analyticAt_fst
  let b : K := meromorphic p Prod.snd analyticAt_snd
  let t : Fin (2*n-1) → K := fun i => meromorphic p (η i) (hη i).1
  let G : Fin (2*n-1) → K := fun i => meromorphic p (gain i) (hgain i).1
  let U := coordinateDerivative p (1,0)
  let V := coordinateDerivative p (0,1)
  have ha : a ≠ 0 := meromorphic_ne_zero p _ analyticAt_fst hp₀.1
  have hb : b ≠ 0 := meromorphic_ne_zero p _ analyticAt_snd hp₀.2
  have hfac := factorization_to_germs p hp₀ (axialModelPair phases n).1 c η (fun i => (hη i).1) hr
  have hfacK := congrArg (Polynomial.map (algebraMap (AnalyticGerm p) K)) hfac
  rw [Polynomial.map_map,germParameterMap_field,
    (fieldAxialPair_map phases n a b ha hb).1] at hfacK
  have hrootsK : (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).1 =
      C (algebraMap ℂ K c)*∏ i, (X-C (t i)) := by
    simpa only [t,meromorphic,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,
      Polynomial.map_X,← IsScalarTower.algebraMap_apply ℂ (AnalyticGerm p) K] using hfacK
  have hGK (i : Fin (2*n-1)) : G i = restoredGain phases n a b (t i) := by
    have hQ := globalPolynomialValue_analytic p hp₀ (axialModelPair phases n).2 (η i) (hη i).1
    have he : meromorphic p (gain i) (hgain i).1 = meromorphic p
        (fun s => s.2*globalPolynomialValue (axialModelPair phases n).2 (η i) s/(η i s)^(n-1))
        ((analyticAt_snd.mul hQ).div ((hη i).1.pow (n-1)) (pow_ne_zero _ (hη i).2)) :=
      (meromorphic_eq _ _ _ _ _).mpr (hg i)
    rw [meromorphic_div p
      (fun s => s.2*globalPolynomialValue (axialModelPair phases n).2 (η i) s)
      (fun s => (η i s)^(n-1)) (analyticAt_snd.mul hQ) ((hη i).1.pow (n-1))
      (pow_ne_zero _ (hη i).2),
      meromorphic_mul p Prod.snd (globalPolynomialValue (axialModelPair phases n).2 (η i))
        analyticAt_snd hQ,
      meromorphic_pow p (η i) (hη i).1 (n-1),
      globalPolynomialValue_meromorphic p hp₀ (axialModelPair phases n).2 (η i) (hη i).1,
      (fieldAxialPair_map phases n a b ha hb).2] at he
    change G i = b*(fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).2.eval (t i)/
      (t i)^(n-1) at he
    rw [he]
    simp only [restoredGain,zpow_neg,zpow_natCast,div_eq_mul_inv]
    ring
  have hid := phase_area_complete_roots phases n hn hp h0 a b ha hb U V
    (coordinateDerivative_constant p (1,0)) (coordinateDerivative_constant p (0,1))
    (algebraMap ℂ K c) ((map_ne_zero (algebraMap ℂ K)).mpr hc) t G hrootsK hGK
  have harea (i : Fin (2*n-1)) : AnalyticAt ℂ (areaCoefficient (η i) (gain i)) p :=
    areaCoefficient_analytic _ _ p (hη i).1 (hgain i).1 (hη i).2 (hgain i).2
  have hcoord : AnalyticAt ℂ (areaCoefficient Prod.fst Prod.snd) p :=
    areaCoefficient_analytic _ _ p analyticAt_fst analyticAt_snd hp₀.1 hp₀.2
  have hmer : meromorphic p (fun s => ∑ i, areaCoefficient (η i) (gain i) s)
      (Finset.analyticAt_fun_sum Finset.univ (fun i _ => harea i)) =
      meromorphic p (fun s => (n:ℂ)*areaCoefficient Prod.fst Prod.snd s)
        (analyticAt_const.mul hcoord) := by
    rw [meromorphic_sum p (fun i => areaCoefficient (η i) (gain i)) harea]
    have heach (i : Fin (2*n-1)) := meromorphic_area p (η i) (gain i)
      (hη i).1 (hgain i).1 (hη i).2 (hgain i).2
    simp_rw [heach]
    rw [meromorphic_mul p (fun _ => (n:ℂ)) (areaCoefficient Prod.fst Prod.snd)
      analyticAt_const hcoord,meromorphic_const,map_natCast,
      meromorphic_area p Prod.fst Prod.snd analyticAt_fst analyticAt_snd hp₀.1 hp₀.2]
    exact hid
  exact ((meromorphic_eq _ _ _ _ _).mp hmer).eq_of_nhds

end HarperSquare.MeanSteps

