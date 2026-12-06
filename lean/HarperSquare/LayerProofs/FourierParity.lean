import HarperSquare.LayerProofs.Symmetry
import HarperSquare.LayerProofs.FourierStop

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set MeasureTheory
namespace HarperSquare.LayerProofs

theorem layer_index_symmetry (f : Flux) (ℓ : ℤ) (t : ℝ) (ht : |t| < 4) :
    B f (-ℓ) t = B f ℓ t := by
  let H : ℝ → ℂ := fun k => phase (-(ℓ:ℝ)*k)*(R f k t:ℂ)
  have hi := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2*Real.pi) H (2*Real.pi)
  simp only [sub_self,sub_zero] at hi
  unfold B
  change (2*Real.pi:ℂ)⁻¹*(∫ k in (0:ℝ)..2*Real.pi, phase (-((-ℓ:ℤ):ℝ)*k)*(R f k t:ℂ)) =
    (2*Real.pi:ℂ)⁻¹*∫ k in (0:ℝ)..2*Real.pi, H k
  rw [← hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro k hk
  dsimp only [H]
  have hc := character_periodic ℓ (-k)
  change phase (-(ℓ:ℝ)*(-k+2*Real.pi)) = phase (-(ℓ:ℝ)*(-k)) at hc
  rw [show 2*Real.pi-k = -k+2*Real.pi by ring,hc,
    prop7.periodic f (-k) t ht,prop7.even_k f k t ht]
  congr 2
  push_cast
  ring

theorem layer_coefficient_integral (f : Flux) (ℓ : ℤ) (d : ℕ) :
    layerTaylor f ℓ d = (2*Real.pi:ℂ)⁻¹*∫ k in (0:ℝ)..2*Real.pi,
      phase (-(ℓ:ℝ)*k)*taylor (fun t : ℝ => (R f k t:ℂ)) d := by
  unfold layerTaylor taylor
  rw [layer_derivative_integral]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [show (fun k : ℝ => phase (-(ℓ:ℝ)*k)*((d.factorial:ℂ)⁻¹*
        iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0)) =
      (fun k => (d.factorial:ℂ)⁻¹*(phase (-(ℓ:ℝ)*k)*
        iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0)) by funext k; ring,
    intervalIntegral.integral_const_mul]
  ring

end HarperSquare.LayerProofs
