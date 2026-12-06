import HarperSquare.ProveWalk.ScalarTimeIntegration

/-! Proposition 6.5, Steps 2--3: affine subdivision of
an actual path preserves its dual-time integral. Zero-length pieces
give the zero-time advance, so a monotone finite partition is enough. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma scalar_time_interval_advance {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Preprint.FlowChart X) (Φ : Preprint.GlobalComplexFlow X)
    (hΦ : ∀ p ∈ C.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => C.localFlow t p))
    (τ : X → ℂ) (hdim : C.dim = 1)
    (hcoord : ∀ p (i : Fin C.dim), C.coord p i = τ p)
    (hfield : ∀ v (i : Fin C.dim), C.field v i = 1)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → X) (hγ : ContinuousOn γ (Icc a b))
    (hin : ∀ s ∈ Icc a b, γ s ∈ C.source)
    (rate : ℝ → ℂ) (hrate : ContinuousOn rate (Icc a b))
    (hτ : ∀ s ∈ Ioo a b, HasDerivAt (fun t => τ (γ t)) (rate s) s) :
    Φ.act (∫ s in a..b, rate s) (γ a) = γ b := by
  by_cases heq : a = b
  · subst b
    simpa only [intervalIntegral.integral_same] using Φ.zero (γ a)
  have hab' : a < b := (lt_or_eq_of_le hab).resolve_right heq
  have hpos : 0 < b-a := sub_pos.mpr hab'
  let δ := b-a
  let κ : ℝ → ℝ := fun s => δ*s+a
  have hclosed : ∀ s ∈ Icc (0:ℝ) 1, κ s ∈ Icc a b := by
    intro s hs
    dsimp only [κ,δ]
    constructor <;> nlinarith [mul_nonneg hpos.le hs.1,mul_nonneg hpos.le (sub_nonneg.mpr hs.2)]
  have hopen : ∀ s ∈ Ioo (0:ℝ) 1, κ s ∈ Ioo a b := by
    intro s hs
    dsimp only [κ,δ]
    constructor <;> nlinarith [mul_pos hpos hs.1,mul_pos hpos (sub_pos.mpr hs.2)]
  have hκ : Continuous κ := by fun_prop
  have hγ' : ContinuousOn (fun s => γ (κ s)) (Icc (0:ℝ) 1) :=
    hγ.comp hκ.continuousOn hclosed
  have hr' : ContinuousOn (fun s => δ • rate (κ s)) (Icc (0:ℝ) 1) := by
    have hc : ContinuousOn (fun _ : ℝ => δ) (Icc (0:ℝ) 1) := continuousOn_const
    simpa only [Pi.smul_apply,Function.comp_def] using! hc.smul (hrate.comp hκ.continuousOn hclosed)
  have hτ' : ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => τ (γ (κ t))) (δ • rate (κ s)) s := by
    intro s hs
    have hk : HasDerivAt κ δ s := by
      simpa only [κ,id_eq,mul_one,one_mul] using! ((hasDerivAt_id s).const_mul δ).add_const a
    simpa only [Function.comp_def] using! (hτ (κ s) (hopen s hs)).scomp s hk
  have hreturn := scalar_time_chart_advance C Φ hΦ τ hdim hcoord hfield
    (fun s => γ (κ s)) hγ' (fun s hs => hin (κ s) (hclosed s hs))
    (fun s => δ • rate (κ s)) hr' hτ'
  have hInt : (∫ s in (0:ℝ)..1, δ • rate (κ s)) = ∫ s in a..b, rate s := by
    rw [intervalIntegral.integral_smul]
    simpa only [κ,δ,mul_zero,zero_add,mul_one,sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) rate δ a
  rw [hInt] at hreturn
  simpa only [κ,δ,mul_zero,zero_add,mul_one,sub_add_cancel] using hreturn

end HarperSquare.ProveWalk
