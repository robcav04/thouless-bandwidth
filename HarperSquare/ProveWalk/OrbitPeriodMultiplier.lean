import HarperSquare.ProveWalk.OrbitReturns

/-! Proposition 7.3 Step 2: equality of the coordinate
orbit carries the same period to the meromorphic multiplier. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma orbit_period_multiplier {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (T : ℝ) (hper : Preprint.OrbitPeriod Γ T) :
    ∀ t : ℂ, Γ.w (t+T) = Γ.w t := by
  have he : (shiftOrbit Γ T).w = Γ.w := by
    apply meromorphic_nf_eq_of_germ _ _ (shiftOrbit Γ T).w_meromorphic Γ.w_meromorphic
    filter_upwards [(shiftOrbit Γ T).torus_dense 0,Γ.torus_dense 0] with t ht hs
    change Γ.w (t+T) = Γ.w t
    have huT : AnalyticAt ℂ Γ.u (t+T) :=
      (analytic_translate_iff Γ.u T t).mp ht.2.2.2.1
    have huiT : Γ.u (t+T) ≠ -Complex.I := ht.2.2.1
    rw [Γ.multiplier _ huT huiT,Γ.multiplier _ hs.2.2.2.1 hs.2.2.1]
    have hU : Γ.u (t+T) = Γ.u t := congrArg Prod.fst (orbit_period_value Γ T hper t)
    rw [hU]
  exact fun t => congrFun he t

lemma orbit_period_of_shift_germ {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (a b : ℝ)
    (he : (fun t : ℂ => (Γ.u (t+a),Γ.z (t+a))) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (Γ.u (t+b),Γ.z (t+b)))) : Preprint.OrbitPeriod Γ (a-b) := by
  have hU : (shiftOrbit Γ a).u = (shiftOrbit Γ b).u :=
    meromorphic_nf_eq_of_germ _ _ (shiftOrbit Γ a).u_meromorphic
      (shiftOrbit Γ b).u_meromorphic (he.fun_comp Prod.fst)
  have hZ : (shiftOrbit Γ a).z = (shiftOrbit Γ b).z :=
    meromorphic_nf_eq_of_germ _ _ (shiftOrbit Γ a).z_meromorphic
      (shiftOrbit Γ b).z_meromorphic (he.fun_comp Prod.snd)
  intro s
  filter_upwards [] with t
  have hu : Γ.u ((t-b)+a) = Γ.u ((t-b)+b) := congrFun hU (t-b)
  have hz : Γ.z ((t-b)+a) = Γ.z ((t-b)+b) := congrFun hZ (t-b)
  have h₁ : t-(b:ℂ)+(a:ℂ) = t+(↑(a-b):ℂ) := by push_cast; ring
  have h₂ : t-(b:ℂ)+(b:ℂ) = t := sub_add_cancel t b
  rw [h₁,h₂] at hu hz
  exact Prod.ext hu hz

end HarperSquare.ProveWalk
