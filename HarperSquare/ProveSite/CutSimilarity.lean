import HarperSquare.ProveSite.CutGauge

/-! Section 2 and Proposition 5.1: choose the transverse frame at opposite wraps
with initial transverse eigenvalue -1. Its reversed site coordinates
identify the literal cut tick with the magnetic block at wraps (1,-1).
This is the basis identification used before Proposition 5.3's Schur step. -/
noncomputable section
open Matrix Polynomial
namespace HarperSquare.ProveSite

theorem opposite_cut_frame (f : Flux) :
    ∃ C : RowProofs.TransverseFrame f 0 (Real.pi/f.q), C.Y = -1 := by
  obtain ⟨C⟩ := RowProofs.exists_transverse_frame f 0 (Real.pi/f.q)
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hphase : phase ((f.q:ℝ)*(Real.pi/f.q)) = -1 := by
    rw [mul_div_cancel₀ _ hq]
    exact Complex.exp_pi_mul_I
  have hY : C.Y^f.q = (-1:ℂ)^f.q := by
    rw [RowProofs.frame_Y_power,hphase]
    simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,div_one,pow_succ]
    ring
  have hneg : (-C.Y)^f.q = 1 := by
    rw [neg_pow,hY,← mul_pow]
    norm_num
  letI : NeZero f.q := ⟨f.q_pos.ne'⟩
  obtain ⟨i,hi,he⟩ := (omega_primitive f).eq_pow_of_pow_eq_one hneg
  refine ⟨RowProofs.shiftedFrame C (f.q-i),?_⟩
  change omega f^(f.q-i)*C.Y = -1
  rw [RowProofs.omega_complement f i hi.le,he]
  have hn := RowProofs.frame_Y_ne_zero C
  field_simp

def cutCoordinateMatrix {f : Flux} (C : RowProofs.TransverseFrame f 0 (Real.pi/f.q)) :
    Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ := fun i j =>
  if i.1=j.1 then RowProofs.frameRow C (f.q-i.2.val) j.2 else 0

theorem cutCoordinate_apply {f : Flux} (C : RowProofs.TransverseFrame f 0 (Real.pi/f.q))
    (ψ : EndVector f) (b : Bool) (j : Fin f.q) :
    (cutCoordinateMatrix C).mulVec ψ (b,j) =
      RowProofs.coordinate C (f.q-j.val) (fun l => ψ (b,l)) := by
  cases b <;>
    simp [cutCoordinateMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      RowProofs.coordinate]

theorem cutCoordinate_reverse {f : Flux} (C : RowProofs.TransverseFrame f 0 (Real.pi/f.q))
    (ψ : EndVector f) (b : Bool) (n : ℕ) (hn : n ≤ f.q) :
    (cutCoordinateMatrix C).mulVec ψ (b,RowProofs.reverseSite f n) =
      RowProofs.coordinate C n (fun l => ψ (b,l)) := by
  rw [cutCoordinate_apply]
  by_cases h0 : n=0
  · subst n
    rw [RowProofs.reverseSite_zero]
    simp only [Nat.sub_zero,RowProofs.coordinate_period,phase,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,one_mul]
  · have hr : (RowProofs.reverseSite f n).val = f.q-n := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hr]
    congr 1
    omega

theorem cutCoordinate_injective {f : Flux}
    (C : RowProofs.TransverseFrame f 0 (Real.pi/f.q)) :
    Function.Injective (cutCoordinateMatrix C).mulVec := by
  apply (injective_iff_map_eq_zero (cutCoordinateMatrix C).mulVecLin).mpr
  intro ψ hψ
  have he (b : Bool) : (fun l => ψ (b,l)) = 0 := by
    apply RowProofs.coordinates_separate C
    intro n hn
    have hh := congrFun hψ (b,RowProofs.reverseSite f n)
    change (cutCoordinateMatrix C).mulVec ψ (b,RowProofs.reverseSite f n)=0 at hh
    rwa [cutCoordinate_reverse C ψ b n hn.le] at hh
  funext ⟨b,j⟩
  exact congrFun (he b) j

/-- The common local pulse equations in the transverse frame and cut basis. -/
theorem cutCoordinate_intertwines {f : Flux}
    (C : RowProofs.TransverseFrame f 0 (Real.pi/f.q)) (hY : C.Y = -1) (k : ℝ) :
    reflectingTick f k*cutCoordinateMatrix C =
      cutCoordinateMatrix C*tick f 0 (Real.pi/f.q) k := by
  have he (ψ : EndVector f) (n : ℕ) (hn : n<f.q) :
      (reflectingTick f k).mulVec ((cutCoordinateMatrix C).mulVec ψ)
          (false,RowProofs.reverseSite f n) =
        (cutCoordinateMatrix C).mulVec ((tick f 0 (Real.pi/f.q) k).mulVec ψ)
          (false,RowProofs.reverseSite f n) ∧
      (reflectingTick f k).mulVec ((cutCoordinateMatrix C).mulVec ψ)
          (true,RowProofs.reverseSite f (n+1)) =
        (cutCoordinateMatrix C).mulVec ((tick f 0 (Real.pi/f.q) k).mulVec ψ)
          (true,RowProofs.reverseSite f (n+1)) := by
    obtain ⟨hr,hy,hzero⟩ := RowProofs.reverseSite_step f n hn
    have hc := RowProofs.cut_local_action f k ((cutCoordinateMatrix C).mulVec ψ)
      (RowProofs.reverseSite f (n+1))
    rw [hr,hy] at hc
    have hp := RowProofs.physical_local_action C k ψ n
    simp only [hY,mul_neg_one] at hp
    rw [cutCoordinate_reverse C ψ true n hn.le,
      cutCoordinate_reverse C ψ false (n+1) (by omega)] at hc
    rw [cutCoordinate_reverse C _ false n hn.le,
      cutCoordinate_reverse C _ true (n+1) (by omega)]
    exact ⟨hc.1.trans hp.1.symm,hc.2.trans hp.2.symm⟩
  have hreverse (j : Fin f.q) :
      RowProofs.reverseSite f (f.q-j.val) = j := by
    apply Fin.ext
    change (f.q-(f.q-j.val))%f.q=j.val
    rw [Nat.sub_sub_self j.isLt.le,Nat.mod_eq_of_lt j.isLt]
  have hinter (ψ : EndVector f) :
      (reflectingTick f k).mulVec ((cutCoordinateMatrix C).mulVec ψ) =
        (cutCoordinateMatrix C).mulVec ((tick f 0 (Real.pi/f.q) k).mulVec ψ) := by
    funext ⟨b,j⟩
    cases b with
    | false =>
      by_cases hj : j.val=0
      · have hj0 : j=⟨0,f.q_pos⟩ := Fin.ext hj
        simpa only [RowProofs.reverseSite_zero,hj0] using (he ψ 0 f.q_pos).1
      · have hn : f.q-j.val < f.q := by omega
        simpa only [hreverse j] using (he ψ (f.q-j.val) hn).1
    | true =>
      have hn : f.q-j.val-1 < f.q := by have := f.q_pos; omega
      have hs : f.q-j.val-1+1=f.q-j.val := by have := j.isLt; omega
      simpa only [hs,hreverse j] using (he ψ (f.q-j.val-1) hn).2
  ext i j
  have hv := hinter (Pi.single j 1)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at hv
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun hv i

theorem cut_physical_charpoly (f : Flux) (k : ℝ) :
    (reflectingTick f k).charpoly = (tick f 0 (Real.pi/f.q) k).charpoly := by
  obtain ⟨C,hC⟩ := opposite_cut_frame f
  let T := cutCoordinateMatrix C
  have hT : IsUnit T := Matrix.mulVec_injective_iff_isUnit.mp (cutCoordinate_injective C)
  have hd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  exact energy_charpoly_intertwine _ _ T T⁻¹
    (Matrix.mul_nonsing_inv T hd) (Matrix.nonsing_inv_mul T hd)
    (cutCoordinate_intertwines C hC k)

/-- Proposition 5.1's tick determinant identity at opposite wraps. -/
theorem cut_tick_polynomial (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (z : ℂ) (hz : z≠0) :
    (reflectingTick f k).charpoly.eval z =
      (z/r (rapidity k))^f.q*D f (rapidity k) z := by
  rw [cut_physical_charpoly,prop6a_chambers f 0 (Real.pi/f.q) k hk z hz]
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  rw [mul_div_cancel₀ _ hq]
  have hp : phase Real.pi = -1 := Complex.exp_pi_mul_I
  simp [hp,phase]
end HarperSquare.ProveSite



