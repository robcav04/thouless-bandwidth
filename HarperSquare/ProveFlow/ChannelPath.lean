import HarperSquare.ProveFlow.ChannelTransition

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

def channelTorus (c : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1,if c then r q.1/q.2 else q.2/r q.1)

theorem channel_path_push (f : Flux) (c : Bool) (α : ℂ → ℂ × ℂ) (t : ℂ)
    (hq : α t ∈ channelAmbient f c) (hr : r (α t).1 ≠ 0)
    (hα : HasDerivAt α (channelVelocity f c (α t)) t) :
    HasDerivAt (fun s => channelTorus c (α s)) (torusVelocity f (channelTorus c (α t))) t := by
  let q := α t
  let z := (channelTorus c q).2
  have hrq : r q.1 ≠ 0 := hr
  have hu : q.1 ≠ 0 := hq.1
  have hv : q.2 ≠ 0 := hq.2.1
  have hz : z ≠ 0 := by
    cases c
    · exact div_ne_zero hv hr
    · exact div_ne_zero hr hv
  have hreturn : torusChannelCoord c q.1 z = q := by
    have hV : (torusChannelCoord c q.1 z).2 = q.2 := by
      cases c
      · change r q.1*(q.2/r q.1) = q.2
        field_simp [hrq] <;> ring
      · change r q.1/(r q.1/q.2) = q.2
        field_simp [hrq,hv] <;> ring
    exact Prod.ext rfl hV
  have hM := channelVelocity_torus_change f c q.1 z hu hz hr
  rw [hreturn] at hM
  have hMU : (channelVelocity f c q).1 = (torusVelocity f (channelTorus c q)).1 := hM.1
  have hMV : (channelVelocity f c q).2 =
      channelUJac c q.1 z*(torusVelocity f (channelTorus c q)).1+
      channelZJac c q.1 z*(torusVelocity f (channelTorus c q)).2 := hM.2
  have hU : HasDerivAt (fun s => (α s).1) (channelVelocity f c q).1 t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hV : HasDerivAt (fun s => (α s).2) (channelVelocity f c q).2 t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hR : HasDerivAt (fun s => r (α s).1)
      ((1-q.1⁻¹^2)*(channelVelocity f c q).1) t := by
    simpa only [Function.comp_def] using (r_hasDerivAt q.1 hu).comp t hU
  have hU' : HasDerivAt (fun s => (α s).1) (torusVelocity f (channelTorus c q)).1 t := by
    simpa only [hMU] using hU
  cases c
  · have hZ := hV.div hR hr
    have hcoef : ((channelVelocity f false q).2*r q.1-q.2*((1-q.1⁻¹^2)*(channelVelocity f false q).1))/(r q.1)^2 =
        (torusVelocity f (channelTorus false q)).2 := by
      rw [hMU,hMV]
      generalize (torusVelocity f (channelTorus false q)).1 = A
      generalize (torusVelocity f (channelTorus false q)).2 = B
      simp only [channelUJac,channelZJac,z,channelTorus,Bool.false_eq_true,ite_false]
      field_simp [hu,hv,hrq] <;> ring
    rw [hcoef] at hZ
    exact hU'.prodMk hZ
  · have hZ := hR.div hV hv
    have hcoef : (((1-q.1⁻¹^2)*(channelVelocity f true q).1)*q.2-r q.1*(channelVelocity f true q).2)/q.2^2 =
        (torusVelocity f (channelTorus true q)).2 := by
      rw [hMU,hMV]
      generalize (torusVelocity f (channelTorus true q)).1 = A
      generalize (torusVelocity f (channelTorus true q)).2 = B
      simp only [channelUJac,channelZJac,z,channelTorus,ite_true]
      field_simp [hu,hv,hrq] <;> ring
    rw [hcoef] at hZ
    exact hU'.prodMk hZ

end HarperSquare.ProveFlow
