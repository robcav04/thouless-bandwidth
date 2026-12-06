import HarperSquare.ProveWalk.SquareTrueLocal
import HarperSquare.ProveWalk.PhysicalSquareGerm
import HarperSquare.ProveWalk.MeromorphicGermBridge

/-! Proposition 6.5 Step 3: compare the common physical
base-point return on the actual compact quartic with the complete
one-site coordinate germs, then apply Lemma 6.4(ii) as stated. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

def squarePhysicalPatch (x : ℝ) : Preprint.SquarePatch x :=
  ⟨(0,1),by norm_num [Preprint.SquarePatch,Preprint.squareQuartic]⟩

def squarePhysicalPoint (x : ℝ) : Preprint.SquareCurve x :=
  Preprint.squarePatchMap x true (squarePhysicalPatch x)

lemma SquareFlowModel.physical_germ {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) :
    ∃ g : Preprint.LevelGerm freeFlux x, AnalyticAt ℂ g.u 0 ∧ g.u 0 = 0 ∧
      g.u =ᶠ[𝓝 (0:ℂ)] (fun t => (squareRawCoordinates x (M.flow.act t (squarePhysicalPoint x))).1) ∧
      g.z =ᶠ[𝓝 (0:ℂ)] (fun t => squareRawZ x (M.flow.act t (squarePhysicalPoint x))) := by
  obtain ⟨q,hqa,hq0,heq,hvel⟩ := M.true_local_curve hx (squarePhysicalPatch x)
  have hq0' : (q 0).val = ((0,1):TimePair) := congrArg Subtype.val hq0
  let g := physicalSquareGerm x q hq0' hqa hvel
  have hu : g.u = (fun t => (q t).val.1) := (physical_square_germ_coordinates x q hq0' hqa hvel).1
  have hz : g.z = (fun t => recoveredSquareZ x (q t).val) := (physical_square_germ_coordinates x q hq0' hqa hvel).2
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [hu]
    exact analyticAt_fst.comp hqa
  · rw [hu]
    change (q 0).val.1 = 0
    rw [hq0']
  · rw [hu]
    exact (heq.fun_comp Prod.fst).symm
  · rw [hz]
    change (fun t => recoveredSquareZ x (q t).val) =ᶠ[𝓝 (0:ℂ)]
      (fun t => recoveredSquareZ x (squareRawCoordinates x (M.flow.act t (squarePhysicalPoint x))))
    exact (heq.fun_comp (recoveredSquareZ x)).symm

lemma SquareFlowModel.real_return_quantized {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (T : ℝ)
    (hreturn : M.flow.act (T:ℂ) (squarePhysicalPoint x) = squarePhysicalPoint x) :
    ∃ n : ℤ, T = n*(4*K x) := by
  obtain ⟨g,hga,hg0,hgu,hgz⟩ := M.physical_germ hx
  obtain ⟨Γ,hΓu,hΓz⟩ := Preprint.complete_level_flow freeFlux x hx g
  have hΓrawU := hΓu.trans (hgu.filter_mono nhdsWithin_le_nhds)
  have hΓrawZ := hΓz.trans (hgz.filter_mono nhdsWithin_le_nhds)
  obtain ⟨hw,hphys⟩ := complete_orbit_physical_zero Γ g.u hga hg0 hΓu
  have hmodel : ∀ t : ℂ, M.flow.act (t+(T:ℂ)) (squarePhysicalPoint x) =
      M.flow.act t (squarePhysicalPoint x) := by
    intro t
    rw [M.flow.add,hreturn]
  have hpU : (fun t : ℂ => Γ.u (t+(T:ℂ))) =ᶠ[𝓝[≠] (0:ℂ)] Γ.u :=
    meromorphic_transfer_period Γ.u
      (fun t => (squareRawCoordinates x (M.flow.act t (squarePhysicalPoint x))).1)
      Γ.u_meromorphic.meromorphicOn (M.raw_meromorphic hx (squarePhysicalPoint x)).1 hΓrawU T
      (fun t => congrArg (fun P => (squareRawCoordinates x P).1) (hmodel t))
  have hpZ : (fun t : ℂ => Γ.z (t+(T:ℂ))) =ᶠ[𝓝[≠] (0:ℂ)] Γ.z :=
    meromorphic_transfer_period Γ.z
      (fun t => squareRawZ x (M.flow.act t (squarePhysicalPoint x)))
      Γ.z_meromorphic.meromorphicOn (M.raw_z_meromorphic hx (squarePhysicalPoint x)) hΓrawZ T
      (fun t => congrArg (squareRawZ x) (hmodel t))
  apply (Preprint.one_site_real_periods freeFlux rfl x hx Γ hw hphys T).mp
  filter_upwards [hpU,hpZ] with t htU htZ
  exact Prod.ext htU htZ

end HarperSquare.ProveWalk
