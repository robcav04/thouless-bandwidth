import HarperSquare.ProveWalk.RecoveredCurveVelocity

/-! Lemma 6.4(ii) and Proposition 6.5 Step 3: the
resolved physical point (u,R)=(0,1) has multiplier w=-1. Its
actual quartic elapsed-time trajectory supplies a moving one-site germ. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

def physicalSquareGerm (x : ℝ) (q : ℂ → Preprint.SquarePatch x)
    (hq0 : (q 0).val = ((0,1):TimePair))
    (hqa : AnalyticAt ℂ (fun t => (q t).val) 0)
    (hvel : ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ (fun s => (q s).val) t ∧
      HasDerivAt (fun s => (q s).val) (Preprint.squareVelocity x true (q t).val) t) :
    Preprint.LevelGerm freeFlux x := by
  let u : ℂ → ℂ := fun t => (q t).val.1
  let z : ℂ → ℂ := fun t => recoveredSquareZ x (q t).val
  have hua : AnalyticAt ℂ u 0 := analyticAt_fst.comp hqa
  have hd0 : 1+(q 0).val.1^2 ≠ 0 := by rw [hq0]; norm_num
  have hza : AnalyticAt ℂ z 0 := AnalyticAt.comp (f := fun s => (q s).val) (g := recoveredSquareZ x) (x := 0)
    (recoveredSquareZ_analytic x (q 0).val hd0) hqa
  have hu0 : u 0 = 0 := by change (q 0).val.1 = 0; rw [hq0]
  have hdu : HasDerivAt u (1/2:ℂ) 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := (q 0).val)).comp_hasDerivAt 0 hvel.self_of_nhds.2
    simpa only [u,Function.comp_def,hq0,Preprint.squareVelocity,ite_true] using! h
  have hU : ∀ᶠ t : ℂ in 𝓝[≠] 0, u t ≠ 0 := hdu.eventually_ne (by norm_num)
  have hD : ∀ᶠ t : ℂ in 𝓝 0, 1+(q t).val.1^2 ≠ 0 :=
    (show ContinuousAt (fun t : ℂ => 1+(q t).val.1^2) 0 from
      continuousAt_const.add (hua.continuousAt.pow 2)).eventually_ne hd0
  have hR : ∀ᶠ t : ℂ in 𝓝 0, (q t).val.2 ≠ 0 :=
    (show AnalyticAt ℂ (fun t => (q t).val.2) 0 from analyticAt_snd.comp hqa).continuousAt.eventually_ne
      (by rw [hq0]; norm_num)
  refine {
    u := u
    z := z
    u_meromorphic := hua.meromorphicAt
    z_meromorphic := hza.meromorphicAt
    regular := ?_
    moving := ?_ }
  · filter_upwards [hU,hD.filter_mono nhdsWithin_le_nhds,hR.filter_mono nhdsWithin_le_nhds,
      hvel.filter_mono nhdsWithin_le_nhds] with t htU htD htR htV
    have hZ := (recovered_square_z_data x (q t) htD).1
    have hUa : AnalyticAt ℂ u t := analyticAt_fst.comp htV.1
    have hZa : AnalyticAt ℂ z t := AnalyticAt.comp (f := fun s => (q s).val) (g := recoveredSquareZ x) (x := t)
      (recoveredSquareZ_analytic x (q t).val htD) htV.1
    have hγ := recovered_curve_velocity x q t htV.1 htV.2 htU htD htR
    have hlevel : D freeFlux (u t) (z t) = (4*x:ℂ) := by
      have hs := recovered_square_level x (q t) htU htD
      rw [freeFlux_D]
      change hop (u t)*hop (z t) = (4*x:ℂ)
      change hop (u t)*hop (z t)/4 = (x:ℂ) at hs
      push_cast
      linear_combination 4*hs
    refine ⟨htU,hZ,hUa,hZa,hlevel,?_,?_⟩
    · exact (hasFDerivAt_fst (𝕜 := ℂ) (p := ((u t,z t):TimePair))).comp_hasDerivAt t hγ
    · exact (hasFDerivAt_snd (𝕜 := ℂ) (p := ((u t,z t):TimePair))).comp_hasDerivAt t hγ
  · rintro ⟨a,b,heq⟩
    have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, u t ≠ a := hdu.eventually_ne (by norm_num)
    obtain ⟨t,he,hn⟩ := (heq.and hne).exists
    exact hn (congrArg Prod.fst he)

lemma physical_square_germ_coordinates (x : ℝ) (q : ℂ → Preprint.SquarePatch x)
    (hq0 : (q 0).val = ((0,1):TimePair))
    (hqa : AnalyticAt ℂ (fun t => (q t).val) 0)
    (hvel : ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ (fun s => (q s).val) t ∧
      HasDerivAt (fun s => (q s).val) (Preprint.squareVelocity x true (q t).val) t) :
    (physicalSquareGerm x q hq0 hqa hvel).u = (fun t => (q t).val.1) ∧
      (physicalSquareGerm x q hq0 hqa hvel).z = (fun t => recoveredSquareZ x (q t).val) := ⟨rfl,rfl⟩

end HarperSquare.ProveWalk




