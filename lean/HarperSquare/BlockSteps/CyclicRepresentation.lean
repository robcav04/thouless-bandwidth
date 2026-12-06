import HarperSquare.EnergyFourier
import HarperSquare.RowProofs.Spectral
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Section 2, diagonal-model identification: the U-translates of a
V-eigenvector exhaust the q distinct eigenvalues. This is the printed
cyclic representation argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Module Finset
namespace HarperSquare.BlockSteps

theorem inverse_powers {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : A*B = 1) (j : ℕ) : A^j*B^j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ A,pow_succ' B]
    calc
      _ = A^j*(A*B)*B^j := by simp only [mul_assoc]
      _ = 1 := by rw [h,mul_one,ih]

def cyclicVector {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ)
    (j : ℕ) : Fin n → ℂ := (star (U : Matrix (Fin n) (Fin n) ℂ))^j *ᵥ v

theorem cyclicVector_succ {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) (j : ℕ) :
    cyclicVector U v (j+1) = star (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ cyclicVector U v j := by
  simp only [cyclicVector,pow_succ',mulVec_mulVec]

theorem cyclicVector_ne_zero {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) (hv : v ≠ 0) (j : ℕ) : cyclicVector U v j ≠ 0 := by
  intro hz
  have hh := congrArg (fun w => (U : Matrix (Fin n) (Fin n) ℂ)^j *ᵥ w) hz
  rw [cyclicVector,mulVec_mulVec,inverse_powers _ _ (by
    rw [← Unitary.coe_star]; exact Unitary.coe_mul_star_self U),one_mulVec,mulVec_zero] at hh
  exact hv hh

theorem weyl_star_commutation {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) (ω : ℂ)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ)*V = ω • ((V : Matrix (Fin n) (Fin n) ℂ)*U)) :
    (V : Matrix (Fin n) (Fin n) ℂ)*star (U : Matrix (Fin n) (Fin n) ℂ) =
      ω • (star (U : Matrix (Fin n) (Fin n) ℂ)*(V : Matrix (Fin n) (Fin n) ℂ)) := by
  let A : Matrix (Fin n) (Fin n) ℂ := U
  let B : Matrix (Fin n) (Fin n) ℂ := V
  have h1 : star A*A = 1 := by exact Unitary.coe_star_mul_self U
  have h2 : A*star A = 1 := by exact Unitary.coe_mul_star_self U
  change B*star A = ω • (star A*B)
  calc
    _ = (star A*A)*B*star A := by rw [h1,one_mul]
    _ = star A*(A*B)*star A := by simp only [mul_assoc]
    _ = star A*(ω • (B*A))*star A := by rw [hUV]
    _ = _ := by rw [Matrix.mul_smul,Matrix.smul_mul,mul_assoc,
      mul_assoc,h2,mul_one]

theorem cyclicVector_eigen {n : ℕ} (U V : unitaryGroup (Fin n) ℂ) (ω ζ : ℂ)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ)*V = ω • ((V : Matrix (Fin n) (Fin n) ℂ)*U))
    (v : Fin n → ℂ) (hv : (V : Matrix (Fin n) (Fin n) ℂ)*ᵥv = ζ • v) (j : ℕ) :
    (V : Matrix (Fin n) (Fin n) ℂ)*ᵥcyclicVector U v j =
      (ζ*ω^j) • cyclicVector U v j := by
  induction j with
  | zero => simpa [cyclicVector] using hv
  | succ j ih =>
    rw [cyclicVector_succ,mulVec_mulVec,weyl_star_commutation U V ω hUV,
      smul_mulVec,← mulVec_mulVec,ih,mulVec_smul,smul_smul]
    congr 1
    rw [pow_succ]
    ring

theorem cyclic_vectors_independent (f : Flux) (U V : unitaryGroup (Fin f.q) ℂ)
    (hUV : (U : Block f)*V = omega f • ((V : Block f)*U))
    (ζ : ℂ) (hζ : ζ ≠ 0) (v : Fin f.q → ℂ) (hv : v ≠ 0)
    (heig : (V : Block f)*ᵥv = ζ • v) :
    LinearIndependent ℂ (fun j : Fin f.q => cyclicVector U v j.val) := by
  apply Module.End.eigenvectors_linearIndependent' (V : Block f).toLin'
    (fun j : Fin f.q => ζ*omega f^j.val)
  · intro i j hij
    exact Fin.ext ((omega_primitive f).pow_inj i.isLt j.isLt (mul_left_cancel₀ hζ hij))
  · intro j
    exact ⟨Module.End.mem_eigenspace_iff.mpr
      (cyclicVector_eigen U V (omega f) ζ hUV v heig j.val),
      cyclicVector_ne_zero U v hv j.val⟩

/-- The cyclic V-eigenbasis puts U and V into the printed axial block.
The equation U^q = X_U I supplies exactly its closing phase. -/
theorem cyclic_basis_matrix (f : Flux) (U V : unitaryGroup (Fin f.q) ℂ)
    (hUV : (U : Block f)*V = omega f • ((V : Block f)*U))
    (a b : ℝ) (hperiod : (U : Block f)^f.q = phase a • 1)
    (v : Fin f.q → ℂ) (hv : v ≠ 0) (heig : (V : Block f)*ᵥv = phase b • v) :
    ∃ F : Block f, F.det ≠ 0 ∧
      (U : Block f)*F = F*blockU f a ∧ (V : Block f)*F = F*blockV f b ∧
      ∀ i j, F i j = cyclicVector U v j.val i := by
  classical
  let F : Block f := fun i j => cyclicVector U v j.val i
  have hFU : IsUnit F := linearIndependent_cols_iff_isUnit.mp
    (cyclic_vectors_independent f U V hUV (phase b) (Complex.exp_ne_zero _) v hv heig)
  have hFdet : F.det ≠ 0 := isUnit_iff_ne_zero.mp (F.isUnit_iff_isUnit_det.mp hFU)
  have hrec (j : ℕ) : (U : Block f)*ᵥcyclicVector U v (j+1) = cyclicVector U v j := by
    rw [cyclicVector_succ,mulVec_mulVec,← Unitary.coe_star,Unitary.coe_mul_star_self,one_mulVec]
  have hqstar : (star (U : Block f))^f.q = (phase a)⁻¹ • (1 : Block f) := by
    have hh := congrArg (fun M : Block f => star M) hperiod
    simpa only [star_pow,star_smul,star_one,Complex.star_def,phase_conj] using hh
  have hqv : cyclicVector U v f.q = (phase a)⁻¹ • v := by
    simp only [cyclicVector,hqstar,smul_mulVec,one_mulVec]
  have hboundary : (U : Block f)*ᵥv = phase a • cyclicVector U v (f.q-1) := by
    have hh := hrec (f.q-1)
    rw [Nat.sub_add_cancel f.q_pos,hqv,mulVec_smul] at hh
    have hh' := congrArg (fun w : Fin f.q → ℂ => phase a • w) hh
    simpa only [smul_smul,mul_inv_cancel₀ (show phase a ≠ 0 from Complex.exp_ne_zero _),one_smul] using hh'
  refine ⟨F,hFdet,?_,?_,fun _ _ => rfl⟩
  · ext i j
    change ((U : Block f)*ᵥcyclicVector U v j.val) i = (F*blockU f a) i j
    by_cases hj : j.val = 0
    · let k : Fin f.q := ⟨f.q-1,by have := f.q_pos; omega⟩
      have hcol (m : Fin f.q) : blockU f a m j = if m = k then phase a else 0 := by
        by_cases hm : m = k
        · subst m
          simp [blockU,k,hj,Nat.sub_add_cancel f.q_pos]
        · have hmval : m.val ≠ f.q-1 := by intro hh; exact hm (Fin.ext hh)
          have hlt : m.val+1 < f.q := by have := m.isLt; omega
          have hne : j.val ≠ m.val+1 := by omega
          simp [blockU,Nat.mod_eq_of_lt hlt,hne,hm]
      rw [Matrix.mul_apply]
      simp_rw [hcol]
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
      simp only [hj,cyclicVector,pow_zero,one_mulVec]
      have hh := congrFun hboundary i
      simpa only [Pi.smul_apply,smul_eq_mul,F,k,mul_comm] using hh
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      let k : Fin f.q := ⟨j.val-1,by have := j.isLt; omega⟩
      have hkj : k.val+1 = j.val := Nat.sub_add_cancel hjpos
      have hcol (m : Fin f.q) : blockU f a m j = if m = k then 1 else 0 := by
        by_cases hm : m = k
        · subst m
          have hklt : k.val+1 < f.q := by rw [hkj]; exact j.isLt
          simp [blockU,Nat.mod_eq_of_lt hklt,hkj,Nat.mod_eq_of_lt j.isLt,ne_of_lt j.isLt]
        · have hmval : m.val ≠ j.val-1 := by intro hh; exact hm (Fin.ext hh)
          by_cases hs : m.val+1 = f.q
          · simp [blockU,hs,hj,hm]
          · have hlt : m.val+1 < f.q := by have := m.isLt; omega
            have hne : j.val ≠ m.val+1 := by omega
            simp [blockU,Nat.mod_eq_of_lt hlt,hne,hm]
      rw [Matrix.mul_apply]
      simp_rw [hcol]
      simp only [mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true]
      have hh := congrFun (hrec k.val) i
      simpa only [hkj,F] using hh
  · ext i j
    change ((V : Block f)*ᵥcyclicVector U v j.val) i = (F*blockV f b) i j
    rw [cyclicVector_eigen U V (omega f) (phase b) hUV v heig j.val,blockV_clock]
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mul_smul,Matrix.smul_apply,
      northClock,Matrix.mul_diagonal,F]
    ring

/-- Normalise the starting V-eigenvector. Unitarity preserves each
translate's norm and distinct V-eigenvalues make the translates orthogonal. -/
theorem cyclic_basis_unitary (f : Flux) (U V : unitaryGroup (Fin f.q) ℂ)
    (hUV : (U : Block f)*V = omega f • ((V : Block f)*U)) (b : ℝ)
    (v : Fin f.q → ℂ) (heig : (V : Block f)*ᵥv = phase b • v)
    (hnorm : dotProduct (star v) v = 1) (F : Block f)
    (hF : ∀ i j, F i j = cyclicVector U v j.val i) : F.conjTranspose*F = 1 := by
  have hUs : (star (U : Block f)).conjTranspose*star (U : Block f) = 1 := by
    have hh : (U : Block f)*star (U : Block f) = 1 := by
      rw [← Unitary.coe_star]
      exact Unitary.coe_mul_star_self U
    simpa only [← Matrix.star_eq_conjTranspose,star_star] using hh
  have hn (j : ℕ) : dotProduct (star (cyclicVector U v j)) (cyclicVector U v j) = 1 := by
    induction j with
    | zero => simpa [cyclicVector] using hnorm
    | succ j ih => rw [cyclicVector_succ,RowProofs.unitary_pairing _ hUs,ih]
  ext i j
  change (∑ k, star (F k i)*F k j) = _
  simp_rw [hF]
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq,dotProduct,Pi.star_apply] using hn i.val
  · rw [Matrix.one_apply_ne hij]
    have hphase : phase b ≠ 0 := Complex.exp_ne_zero _
    have hne : phase b*omega f^i.val ≠ phase b*omega f^j.val := by
      intro hh
      exact hij (Fin.ext ((omega_primitive f).pow_inj i.isLt j.isLt (mul_left_cancel₀ hphase hh)))
    have hunit : ‖phase b*omega f^i.val‖ = 1 := by
      simp [norm_mul,norm_pow,phase,Complex.norm_exp,(omega_primitive f).norm'_eq_one f.q_pos.ne']
    exact RowProofs.eigenvectors_orthogonal (V : Block f) (Unitary.coe_star_mul_self V)
      _ _ hunit hne _ _ (cyclicVector_eigen U V _ _ hUV v heig i.val)
        (cyclicVector_eigen U V _ _ hUV v heig j.val)

end HarperSquare.BlockSteps
