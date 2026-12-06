import HarperSquare.ProveSite.CutForm

/-! Proposition 5.3, Step 2: simultaneous site reversal and channel
exchange commutes with the rephased cut tick. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

def cutReversal {q : ℕ} (j : Bool × Fin q) : Bool × Fin q := (!j.1,j.2.rev)

theorem cutReversal_involutive (q : ℕ) : @Function.Involutive (Bool × Fin q) cutReversal := by
  intro ⟨b,j⟩
  simp [cutReversal]

theorem cutShift_reverse (f : Flux) (i j : Fin f.q) :
    cutShift f i.rev j.rev = (cutShift f).conjTranspose i j := by
  by_cases hij : j.val=i.val+1
  · have hr : i.rev.val=j.rev.val+1 := by simp only [Fin.val_rev]; omega
    have hv : i.rev.val=f.q-j.val := by simp only [Fin.val_rev]; omega
    simp only [cutShift,lowerPath,conjTranspose_apply,if_pos hij,if_pos hr]
    rw [hv]
    have hh := prop1_chord_reflection f j.val (by omega) j.isLt
    simpa using congrArg Complex.ofReal hh.symm
  · have hr : ¬ i.rev.val=j.rev.val+1 := by simp only [Fin.val_rev]; omega
    simp only [cutShift,lowerPath,conjTranspose_apply,if_neg hij,if_neg hr,star_zero]

theorem cutPlus_reverse (f : Flux) (k : ℝ) (j : Fin f.q) :
    cutPlus f k j.rev=cutMinus f k j := by
  have hv : j.rev.val=f.q-(j.val+1) := by simp only [Fin.val_rev]
  have he : -((j.val:ℤ)+1) = -((j.val+1:ℕ):ℤ) := by omega
  simp only [cutPlus,cutMinus,hv,RowProofs.omega_complement f (j.val+1) j.isLt,
    he,_root_.zpow_neg,zpow_natCast]

theorem cutMinus_reverse (f : Flux) (k : ℝ) (j : Fin f.q) :
    cutMinus f k j.rev=cutPlus f k j := by
  simpa only [Fin.rev_rev] using (cutPlus_reverse f k j.rev).symm

theorem positiveCut_reversal (f : Flux) (k : ℝ) (i j : Bool × Fin f.q) :
    positiveCutTick f k (cutReversal i) (cutReversal j)=positiveCutTick f k i j := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  have hS := cutShift_reverse f i j
  have hSa : (cutShift f).conjTranspose i.rev j.rev=cutShift f i j := by
    simpa only [Fin.rev_rev] using (cutShift_reverse f i.rev j.rev).symm
  cases b <;> cases c <;>
    simp only [positiveCutTick,channels,cutReversal,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_true,if_false,Matrix.smul_apply,smul_eq_mul,
      hS,hSa,diagonal_apply,Fin.rev_inj,cutPlus_reverse,cutMinus_reverse]

theorem involution_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : ι → ι) (hσ : Function.Involutive σ)
    (hM : ∀ i j, M (σ i) (σ j)=M i j) (ψ : ι → ℂ) :
    M.mulVec (ψ ∘ σ) = M.mulVec ψ ∘ σ := by
  let e := hσ.toPerm σ
  funext i
  change (∑ j, M i j*ψ (σ j)) = ∑ j, M (σ i) j*ψ j
  calc
    _ = ∑ j, M (σ i) (σ j)*ψ (σ j) := by simp only [hM]
    _ = _ := Equiv.sum_comp e (fun j => M (σ i) j*ψ j)

theorem positive_endpoint_moduli (f : Flux) (k : ℝ) (ζ : ℂ)
    (hd : (positiveCutTick f k).charpoly.derivative.eval ζ≠0)
    (ψ : EndVector f) (hψ : (positiveCutTick f k).mulVec ψ=ζ • ψ) (hne : ψ≠0) :
    ‖ψ (false,lastSite f)‖=‖ψ (true,firstSite f)‖ := by
  have he : (positiveCutTick f k).mulVec (ψ ∘ cutReversal)=ζ • (ψ ∘ cutReversal) := by
    rw [involution_mulVec _ cutReversal (cutReversal_involutive f.q) (positiveCut_reversal f k),hψ]
    rfl
  have h := simple_involution_moduli _ ζ hd ψ hψ hne cutReversal
    (cutReversal_involutive f.q) he (false,lastSite f)
  have hr : (lastSite f).rev=firstSite f := by
    apply Fin.ext
    change f.q-(f.q-1+1)=0
    have := f.q_pos
    omega
  simpa only [cutReversal,Bool.not_false,hr] using h.symm

end HarperSquare.ProveSite


