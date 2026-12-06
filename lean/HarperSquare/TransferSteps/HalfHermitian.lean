import HarperSquare.TransferSteps.HermitianBlocks
import HarperSquare.TransferSteps.HermitianQuartic
import HarperSquare.ExampleProofs.PhysicalPauli

/-! Proposition 4.1 Step 2 on the actual magnetic block, using the two-site
flux definition from `ExampleProofs.PhysicalPauli`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix Polynomial
namespace HarperSquare.TransferSteps
open ProveSite

theorem two_block_algebra (u v : ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;u,0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![v,0;0,-v]
    B.conjTranspose*A=-(A*B.conjTranspose) ∧
      A*(A*B.conjTranspose)= -((A*B.conjTranspose)*A) ∧
      B*(A*B.conjTranspose)= -((A*B.conjTranspose)*B) ∧ A.trace=0 ∧ B.trace=0 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
          Matrix.vecMul,dotProduct] <;> ring)
    | (norm_num [Matrix.trace,Fin.sum_univ_two])

theorem trace_channels {q : ℕ} (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    (channels A B C D).trace=A.trace+D.trace := by
  simp [Matrix.trace,channels,Fintype.sum_prod_type,add_comm]

theorem half_block_entries (a b : ℝ) :
    blockU ExampleProofs.twoSiteFlux a=!![0,1;phase a,0] ∧
    blockV ExampleProofs.twoSiteFlux b=!![phase b,0;0,-phase b] := by
  have hf : 2*Real.pi*frequency ExampleProofs.twoSiteFlux=Real.pi := by
    norm_num [frequency,ExampleProofs.twoSiteFlux]
    ring
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [blockU,ExampleProofs.twoSiteFlux]
  · unfold blockV
    rw [hf]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [ExampleProofs.twoSiteFlux,Matrix.diagonal_apply,phase_add,
        show phase Real.pi=-1 from Complex.exp_pi_mul_I,show phase 0=1 by simp [phase]]

theorem anticommute_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A T : Matrix ι ι ℂ) (hU : A.conjTranspose*A=1) (hAT : A*T=-(T*A)) :
    A.conjTranspose*T=-(T*A.conjTranspose) := by
  have hU' := mul_eq_one_comm.mp hU
  have hTA : T*A=-(A*T) := by linear_combination (norm := module) hAT
  calc
    _ = A.conjTranspose*T*(A*A.conjTranspose) := by rw [hU',mul_one]
    _ = A.conjTranspose*(T*A)*A.conjTranspose := by simp [mul_assoc]
    _ = A.conjTranspose*(-(A*T))*A.conjTranspose := by rw [hTA]
    _ = -(T*A.conjTranspose) := by simp [mul_neg,neg_mul,← mul_assoc,hU]

theorem half_hermitian_quartic
    (hP : P ExampleProofs.twoSiteFlux=X^2-C 4)
    (k x : ℝ) (hx : x∈band) :
    (tiedTick ExampleProofs.twoSiteFlux k (4*x)).charpoly = X^4+
      C ((2*Real.cos k-x*Real.sin k^2:ℝ):ℂ)*X^2+1 := by
  let f := ExampleProofs.twoSiteFlux
  letI : Nonempty (Fin f.q) := ⟨⟨0,f.q_pos⟩⟩
  let a := Real.arccos x
  let U := blockU f a
  let V := blockV f (a/2)
  let H := Hblock f a (a/2)
  let T := U*V.conjTranspose
  let W := tick f a (a/2) k
  obtain ⟨hUe,hVe⟩ := half_block_entries a (a/2)
  have hmat := two_block_algebra (phase a) (phase (a/2))
  have hanti : V.conjTranspose*U=-(U*V.conjTranspose) := by
    dsimp [U,V,f]
    rw [hUe,hVe]
    exact hmat.1
  have hUT : U*T=-(T*U) := by
    dsimp [T,U,V,f]
    rw [hUe,hVe]
    exact hmat.2.1
  have hVT : V*T=-(T*V) := by
    dsimp [T,U,V,f]
    rw [hUe,hVe]
    exact hmat.2.2.1
  have hUU : U.conjTranspose*U=1 := StopProofs.blockU_unitary f a
  have hVV : V.conjTranspose*V=1 := StopProofs.blockV_unitary f (a/2)
  have hTT : T.conjTranspose*T=1 :=
    RowProofs.product_unitary _ _ hUU
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hVV)
  have hHT : H*T=-(T*H) := by
    dsimp [H,Hblock]
    change (U+V+U.conjTranspose+V.conjTranspose)*T = -(T*(U+V+U.conjTranspose+V.conjTranspose))
    simp only [add_mul,mul_add,hUT,hVT,anticommute_adjoint U T hUU hUT,
      anticommute_adjoint V T hVV hVT]
    module
  have hTH : T.conjTranspose*H*T = -H := by
    rw [mul_assoc,hHT,mul_neg,← mul_assoc,hTT,one_mul]
  have hcos : Real.cos a=x := Real.cos_arccos hx.1.le hx.2.le
  have hwrap : phase a+(phase a)⁻¹+phase ((f.q:ℝ)*(a/2))+
      (phase ((f.q:ℝ)*(a/2)))⁻¹=(4*x:ℂ) := by
    have hp := phase_pair a
    rw [hcos] at hp
    have hq : (f.q:ℝ)=2 := rfl
    rw [hq,show (2:ℝ)*(a/2)=a by ring]
    linear_combination 2*hp
  have hcp : H.charpoly=X^2-C (4*(1+x):ℂ) := by
    dsimp [H]
    rw [energy_chambers_polynomial,hP,hwrap]
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    norm_num only [Complex.ofRealHom_eq_coe,map_ofNat]
    simp only [map_add,map_mul,map_one,map_ofNat]
    ring
  have hHH : H*H=(4*(1+x):ℂ) • 1 := by
    have hc := Matrix.aeval_self_charpoly H
    rw [hcp] at hc
    simpa only [map_sub,map_pow,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
      pow_two,sub_eq_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,mul_comm] using hc
  let α : ℂ := (Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)
  let β : ℂ := 2*(Real.sin (k/2):ℂ)^2
  let e : ℂ := 4*(1+x)
  let G := channels T 0 0 (1 : Block f)
  have hGG : G.conjTranspose*G=1 := by
    dsimp [G]
    rw [channels_star,channels_mul]
    simpa only [conjTranspose_zero,conjTranspose_one,mul_zero,zero_mul,add_zero,
      zero_add,one_mul,hTT] using channels_one f.q
  have hGG' := mul_eq_one_comm.mp hGG
  have hblocks : W+W.conjTranspose = channels (α • H) ((Complex.I*β) • T)
      ((-Complex.I*β) • T.conjTranspose) (α • H) := by
    have hb1 : 2*Complex.I*(Real.sin (k/2):ℂ)^2=Complex.I*β := by dsimp [β]; ring
    have hb2 : -2*Complex.I*(Real.sin (k/2):ℂ)^2=-Complex.I*β := by dsimp [β]; ring
    have hTc : T.conjTranspose=V*U.conjTranspose := by simp [T]
    dsimp [W]
    rw [tick_hermitian_blocks f a (a/2) k hanti,hb1,hb2,hTc]
  have hchange : G.conjTranspose*(W+W.conjTranspose)*G =
      channels ((-α) • H) ((Complex.I*β) • 1) ((-Complex.I*β) • 1) (α • H) := by
    rw [hblocks]
    exact hermitian_channel_gauge H T α β hTT hTH
  have hsq : (W+W.conjTranspose)*(W+W.conjTranspose)=(α^2*e+β^2) • 1 := by
    have hh := hermitian_channel_square H α β e hHH
    rw [← hchange] at hh
    have he : (G.conjTranspose*(W+W.conjTranspose)*G)*
        (G.conjTranspose*(W+W.conjTranspose)*G) =
        G.conjTranspose*((W+W.conjTranspose)*(W+W.conjTranspose))*G := by
      calc
        _ = G.conjTranspose*(W+W.conjTranspose)*(G*G.conjTranspose)*(W+W.conjTranspose)*G := by
          simp only [mul_assoc]
        _ = _ := by rw [hGG']; simp only [mul_one,mul_assoc]
    rw [he] at hh
    have he' := congrArg (fun A => G*A*G.conjTranspose) hh
    simp only [← mul_assoc,hGG',one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul] at he'
    rwa [mul_assoc _ G G.conjTranspose,hGG',mul_one] at he'
  have htr : W.trace=0 := by
    have htU : U.trace=0 := by dsimp [U,f]; rw [hUe]; exact hmat.2.2.2.1
    have htV : V.trace=0 := by dsimp [V,f]; rw [hVe]; exact hmat.2.2.2.2
    dsimp [W]
    rw [tick,pulse_pair_blocks,trace_channels]
    change (α • (U+V)).trace+(α • (U.conjTranspose+V.conjTranspose)).trace=0
    simp [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_conjTranspose,htU,htV]
  have hcoeff : 2-(α^2*e+β^2)=((2*Real.cos k-x*Real.sin k^2:ℝ):ℂ) := by
    have hs : Real.sin k=2*Real.sin (k/2)*Real.cos (k/2) := by
      simpa only [show 2*(k/2)=k by ring] using Real.sin_two_mul (k/2)
    have hc : Real.cos k=2*Real.cos (k/2)^2-1 := by
      simpa only [show 2*(k/2)=k by ring] using Real.cos_two_mul (k/2)
    have ht := Real.sin_sq_add_cos_sq (k/2)
    have hr : 2-((Real.cos (k/2)*Real.sin (k/2))^2*(4*(1+x))+
        (2*Real.sin (k/2)^2)^2)=2*Real.cos k-x*Real.sin k^2 := by
      rw [hs,hc]
      nlinarith [congrArg (fun v : ℝ => v*Real.sin (k/2)^2) ht]
    dsimp [α,β,e]
    exact_mod_cast hr
  have hq : Fintype.card (Bool × Fin f.q)=4 := by simp [f,ExampleProofs.twoSiteFlux]
  have hresult := unitary_quartic W hq (α^2*e+β^2)
    (StopProofs.tick_unitary f a (a/2) k) (StopProofs.tick_det f a (a/2) k) htr hsq
  rw [hcoeff] at hresult
  convert hresult using 1
  change (tick f (Real.arccos (4*x/4)) (Real.arccos (4*x/4)/2) k).charpoly=_
  rw [show 4*x/4=x by ring]

end HarperSquare.TransferSteps
