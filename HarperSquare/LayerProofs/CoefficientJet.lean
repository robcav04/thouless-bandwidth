import HarperSquare.LayerProofs.SignJet

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HarperSquare.LayerProofs

theorem complexCoeff_add (F G : ℂ → ℂ) (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (n : ℕ) :
    complexCoeff (fun z => F z+G z) n = complexCoeff F n+complexCoeff G n := by
  unfold complexCoeff
  rw [iteratedDeriv_fun_add (hF.contDiffAt (n := n)) (hG.contDiffAt (n := n)),add_div]

theorem complexCoeff_const_mul (c : ℂ) (F : ℂ → ℂ) (n : ℕ) :
    complexCoeff (fun z => c*F z) n = c*complexCoeff F n := by
  unfold complexCoeff
  rw [iteratedDeriv_const_mul_field]
  ring

end HarperSquare.LayerProofs
