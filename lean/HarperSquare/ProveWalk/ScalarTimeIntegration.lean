import HarperSquare.ProveWalk.ProperTimeCoordinates

/-! Lemma 6.4(i) and Proposition 6.5, Step 3: apply
the stated one-chart dual-time theorem to an actual scalar time
chart. Its constant unit vector field identifies the integral with
the ordinary integral of the scalar elapsed-time derivative. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma scalar_time_chart_advance {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Preprint.FlowChart X) (Φ : Preprint.GlobalComplexFlow X)
    (hΦ : ∀ p ∈ C.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => C.localFlow t p))
    (τ : X → ℂ) (hdim : C.dim = 1)
    (hcoord : ∀ p (i : Fin C.dim), C.coord p i = τ p)
    (hfield : ∀ v (i : Fin C.dim), C.field v i = 1)
    (γ : ℝ → X) (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ C.source)
    (a : ℝ → ℂ) (ha : ContinuousOn a (Icc 0 1))
    (hτ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => τ (γ t)) (a s) s) :
    Φ.act (∫ s in (0:ℝ)..1, a s) (γ 0) = γ 1 := by
  let L : ℂ →L[ℂ] (Fin C.dim → ℂ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  have hfun : (fun t : ℝ => C.coord (γ t)) = (fun t => L (τ (γ t))) := by
    funext t i
    exact hcoord (γ t) i
  have hD : ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => C.coord (γ t)) (a s • C.field (C.coord (γ s))) s := by
    intro s hs
    have hL : HasFDerivAt L (L.restrictScalars ℝ) (τ (γ s)) :=
      (show HasFDerivAt L L (τ (γ s)) from L.hasFDerivAt).restrictScalars ℝ
    have hd := hL.comp_hasDerivAt s (hτ s hs)
    have hv : L (a s) = a s • C.field (C.coord (γ s)) := by
      funext i
      change a s = a s*C.field (C.coord (γ s)) i
      rw [hfield,mul_one]
    rw [hfun,← hv]
    exact hd
  let i₀ : Fin C.dim := ⟨0,by omega⟩
  let η : (Fin C.dim → ℂ) → (Fin C.dim → ℂ) →L[ℂ] ℂ :=
    fun _ => ContinuousLinearMap.proj i₀
  have hdual : ∀ s ∈ Icc (0:ℝ) 1, η (C.coord (γ s)) (C.field (C.coord (γ s))) = 1 := by
    intro s _
    exact hfield _ i₀
  have hreturn := Preprint.flow_dual_time C Φ hΦ γ hγ hin a ha hD η hdual
  have hIntegrand : (fun s : ℝ => η (C.coord (γ s)) (a s • C.field (C.coord (γ s)))) = a := by
    funext s
    change a s*C.field (C.coord (γ s)) i₀ = a s
    rw [hfield,mul_one]
  rwa [hIntegrand] at hreturn

end HarperSquare.ProveWalk
