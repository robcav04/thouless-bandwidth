import HarperSquare.ProveSite.CutSimilarity
import HarperSquare.ProveSite.CutReflection

/-! Proposition 5.3, Step 1: specialize the triangular backward Schur
calculation to the actual rephased cut tick. -/
noncomputable section
open scoped Topology
open Matrix Polynomial Filter
namespace HarperSquare.ProveSite

theorem channels_det {q : ℕ} (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    (channels A B C D).det=(Matrix.fromBlocks A B C D).det := by
  have he : channels A B C D=(Matrix.fromBlocks A B C D).submatrix
      (Equiv.boolProdEquivSum (Fin q)) (Equiv.boolProdEquivSum (Fin q)) := by
    ext ⟨b,i⟩ ⟨c,j⟩
    cases b <;> cases c <;> rfl
  rw [he,Matrix.det_submatrix_equiv_self]

theorem positive_pencil_channels (f : Flux) (k : ℝ) (z lam : ℂ) :
    z • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-positiveCutTick f k-
      Matrix.single (false,firstSite f) (false,lastSite f) lam =
    channels (z • 1-cutAlpha k • cutShift f-Matrix.single (firstSite f) (lastSite f) lam)
      (Complex.I • diagonal (cutPlus f k)) (Complex.I • diagonal (cutMinus f k))
      (z • 1-cutAlpha k • (cutShift f).conjTranspose) := by
  classical
  ext ⟨b,i⟩ ⟨c,j⟩
  cases b <;> cases c <;>
    simp [positiveCutTick,channels,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.single,Prod.mk.injEq] <;> ring

theorem positive_link_det (f : Flux) (k : ℝ) (z lam : ℂ) (hz : z≠0) :
    (z • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-positiveCutTick f k-
      Matrix.single (false,firstSite f) (false,lastSite f) lam).det =
    (z • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-positiveCutTick f k).det-
      z^f.q*lam*(cutAlpha k^(f.q-1)*(f.q:ℂ)) := by
  have hp : (∏ j ∈ Finset.range (f.q-1),(chord f (j+1):ℂ))=(f.q:ℂ) := by
    exact_mod_cast prop1_chord_product f
  have h0 := congrArg Matrix.det (positive_pencil_channels f k z 0)
  simp only [Matrix.single_zero,sub_zero,channels_det] at h0
  rw [positive_pencil_channels,channels_det,h0]
  simpa only [cutShift,firstSite,lastSite,hp] using
    cut_block_link_det f.q f.q_pos (fun j => (chord f j:ℂ)) (cutAlpha k) z lam hz
      (cutPlus f k) (cutMinus f k)

theorem positive_corner (f : Flux) (k : ℝ) (z : ℂ) (hz : z≠0) :
    (z • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-positiveCutTick f k).adjugate
      (false,lastSite f) (false,firstSite f)=z^f.q*(cutAlpha k^(f.q-1)*(f.q:ℂ)) := by
  have hh := positive_link_det f k z 1 hz
  rw [det_sub_single_ring] at hh
  linear_combination -hh

theorem positive_charpoly (f : Flux) (k : ℝ) :
    (positiveCutTick f k).charpoly=(reflectingTick f k).charpoly := by
  obtain ⟨d,hd,hg⟩ := positive_cut_gauge f
  have hu : (siteGauge d).conjTranspose*siteGauge d=1 :=
    diagonal_unitary (fun j : Bool × Fin f.q => d j.2) (fun j => hd j.2)
  have hu' := mul_eq_one_comm.mp hu
  rw [← hg k,Matrix.charpoly_mul_comm,← mul_assoc,hu',one_mul]

theorem cut_tied_charpoly (f : Flux) (k : ℝ) (hk : Real.sin k≠0) :
    (reflectingTick f k).charpoly=(tiedTick f k 0).charpoly := by
  let F : ℝ → ℂ := fun x => (x:ℂ)+Complex.I
  have hi : Function.Injective F := by
    intro x y h
    have hh := congrArg Complex.re h
    simpa [F] using hh
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro z ⟨x,rfl⟩
  have hz : F x≠0 := by
    intro h
    have hh := congrArg Complex.im h
    norm_num [F] at hh
  change (reflectingTick f k).charpoly.eval (F x)=(tiedTick f k 0).charpoly.eval (F x)
  rw [cut_tick_polynomial f k hk (F x) hz,
    prop7_tied_tick_polynomial f k 0 hk (by norm_num) (F x) hz]
  simp

theorem positive_chambers_derivative (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (z : ℂ) (hz : z≠0) (hr : (positiveCutTick f k).charpoly.eval z=0) :
    (positiveCutTick f k).charpoly.derivative.eval z=
      (z/r (rapidity k))^f.q*deriv (D f (rapidity k)) z := by
  rw [positive_charpoly,cut_physical_charpoly] at hr ⊢
  exact prop6a_chambers_derivative f 0 (Real.pi/f.q) k hk z hz hr

end HarperSquare.ProveSite

