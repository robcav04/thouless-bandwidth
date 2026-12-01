import HarperSquare.Clock

/-! The undivided Landau pulse equation in Proposition 6.1.
These identities precede the scalar axial updates and do not use a
conjugation between the axial and diagonal transfer matrices. -/
set_option autoImplicit false
noncomputable section
open Matrix
namespace HarperSquare.ProveWalk

def landauTransferStep (u z η : ℂ) : Mat₂ ℂ :=
  !![(z/u)⁻¹,1-η/(u*z);0,1]*!![1,0;u*z-η⁻¹,z/u]

def landauTransfer (ω : ℂ) (n : ℕ) (u z η : ℂ) : Mat₂ ℂ :=
  ordered (fun j => landauTransferStep u z (ω^j*η)) n

lemma landauTransfer_det (ω : ℂ) (n : ℕ) (u z η : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (landauTransfer ω n u z η).det = 1 := by
  induction n with
  | zero => simp [landauTransfer,ordered]
  | succ n ih =>
    change (landauTransferStep u z (ω^n*η)*landauTransfer ω n u z η).det = 1
    rw [Matrix.det_mul,ih,mul_one,landauTransferStep,Matrix.det_mul]
    simp [Matrix.det_fin_two]
    field_simp [hu,hz]

/-- East translation gives eta_j=omega^j*eta in the Landau basis. -/
lemma blockU_power_blockV (f : Flux) (a b : ℝ) (n : ℕ) :
    (blockU f a)^n*blockV f b = omega f^n • (blockV f b*(blockU f a)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,← Matrix.mul_assoc,
      RowProofs.physical_weyl,Matrix.smul_mul,smul_smul]
    simp only [pow_succ',Matrix.mul_assoc,mul_comm (omega f^n) (omega f)]

lemma blockU_power_blockV_star (f : Flux) (a b : ℝ) (n : ℕ) :
    (blockU f a)^n*(blockV f b).conjTranspose =
      (omega f^n)⁻¹ • ((blockV f b).conjTranspose*(blockU f a)^n) := by
  let U := blockU f a
  let V := blockV f b
  have hV := RowProofs.physical_v_unitary f b
  have hV' := mul_eq_one_comm.mp hV
  change V.conjTranspose*V = 1 at hV
  change V*V.conjTranspose = 1 at hV'
  have he : V.conjTranspose*U^n = omega f^n • (U^n*V.conjTranspose) := by
    calc
      V.conjTranspose*U^n = (V.conjTranspose*U^n)*(V*V.conjTranspose) := by
        rw [hV',Matrix.mul_one]
      _ = V.conjTranspose*(U^n*V)*V.conjTranspose := by noncomm_ring
      _ = V.conjTranspose*(omega f^n • (V*U^n))*V.conjTranspose := by
        rw [blockU_power_blockV]
      _ = omega f^n • (U^n*V.conjTranspose) := by
        simp only [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,hV,Matrix.one_mul]
  change U^n*V.conjTranspose = _
  rw [he,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (omega_ne_zero f)),one_smul]

lemma blockU_running_action (f : Flux) (a : ℝ) (j : Fin f.q)
    (hj : j.val+1 < f.q) (w : Fin f.q → ℂ) :
    (blockU f a).mulVec w j = w ⟨j.val+1,hj⟩ := by
  classical
  have hwrap : j.val+1 ≠ f.q := ne_of_lt hj
  have he (m : Fin f.q) : (m.val = j.val+1) ↔ m = ⟨j.val+1,hj⟩ := by
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; exact congrArg Fin.val h
  simp only [Matrix.mulVec,dotProduct,blockU,Nat.mod_eq_of_lt hj,if_neg hwrap,he]
  simp

/-- Sampling the first site after j east shifts samples site j before
the first wrap. It makes the initial axial pair detect an eigenvector. -/
lemma blockU_power_samples (f : Flux) (a : ℝ) (n : ℕ) (hn : n < f.q)
    (w : Fin f.q → ℂ) :
    ((blockU f a)^n).mulVec w ⟨0,f.q_pos⟩ = w ⟨n,hn⟩ := by
  revert hn
  induction n generalizing w with
  | zero => intro hn; simp
  | succ n ih =>
    intro hn
    rw [pow_succ,← Matrix.mulVec_mulVec,ih ((blockU f a).mulVec w) (by omega)]
    exact blockU_running_action f a ⟨n,by omega⟩ hn w

lemma blockU_samples_separate (f : Flux) (a : ℝ) (w : Fin f.q → ℂ)
    (hw : ∀ n, n < f.q → ((blockU f a)^n).mulVec w ⟨0,f.q_pos⟩ = 0) : w = 0 := by
  funext j
  exact (blockU_power_samples f a j.val j.isLt w).symm.trans (hw j.val j.isLt)

/-- The two displayed scalar pulse equations, rescaled exactly by u/i
as in the first paragraph of the proof of Proposition 6.1. -/
lemma rescaled_landau_updates (u z η first second previous next : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0)
    (hfirst : first = Complex.I*(z-η⁻¹/u)*second+(z/u)*previous)
    (hsecond : next = Complex.I*(η/z-u)*first+(u/z)*second) :
    (u/Complex.I)*first = (z/u)*((u/Complex.I)*previous)+(u*z-η⁻¹)*second ∧
    next = (z/u)⁻¹*second+(1-η/(u*z))*((u/Complex.I)*first) := by
  constructor
  · linear_combination (norm := (field_simp [hu,hz,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]))
      (u/Complex.I)*hfirst
  · linear_combination (norm := (field_simp [hu,hz,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]))
      hsecond

lemma landau_vector_update (u z η first second previous next : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0)
    (hfirst : first = Complex.I*(z-η⁻¹/u)*second+(z/u)*previous)
    (hsecond : next = Complex.I*(η/z-u)*first+(u/z)*second) :
    (landauTransferStep u z η).mulVec ![second,(u/Complex.I)*previous] =
      ![next,(u/Complex.I)*first] := by
  have hh := rescaled_landau_updates u z η first second previous next hu hz hfirst hsecond
  have he : (!![1,0;u*z-η⁻¹,z/u] : Mat₂ ℂ).mulVec ![second,(u/Complex.I)*previous] =
      ![second,(u/Complex.I)*first] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_comm] using hh.1.symm
  rw [landauTransferStep,← Matrix.mulVec_mulVec,he]
  ext i
  fin_cases i
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hh.2.symm
  · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma inverse_pulse (f : Flux) (A : Block f) (k : ℝ)
    (hA : A.conjTranspose*A = 1) :
    (((Real.cos (k/2):ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      ((Real.sin (k/2):ℂ)*Complex.I) • swap f A)*pulse f A k) = 1 := by
  have he : ((Real.cos (k/2):ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      ((Real.sin (k/2):ℂ)*Complex.I) • swap f A) = (pulse f A k).conjTranspose := by
    simp only [pulse,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
      StopProofs.swap_hermitian,star_mul,Complex.star_def,Complex.conj_ofReal,
      Complex.conj_I,neg_mul,mul_comm Complex.I (Real.sin (k/2):ℂ),neg_smul,sub_eq_add_neg]
  rw [he]
  exact StopProofs.pulse_unitary f A k hA

/-- The physical tick equation, before any division by a channel entry,
in exactly the pulse form used at the start of Proposition 6.1. -/
lemma landau_pulse_equation (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v) :
    (((rapidity k:ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      Complex.I • swap f (blockU f a)).mulVec (z • v)) =
    (((rapidity k:ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)+
      Complex.I • swap f (blockV f b))*(-Complex.I) • swap f 1).mulVec v := by
  let c : ℂ := Real.cos (k/2)
  let s : ℂ := Real.sin (k/2)
  have hsR : Real.sin (k/2) ≠ 0 := by
    intro h
    apply hk
    calc
      Real.sin k = 2*Real.sin (k/2)*Real.cos (k/2) := by
        simpa only [show 2*(k/2) = k by ring] using Real.sin_two_mul (k/2)
      _ = 0 := by rw [h]; ring
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsR
  have hcs : s*(rapidity k:ℂ) = c := by
    dsimp [s,c,rapidity]
    rw [Complex.ofReal_div]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsR)
  let L := (rapidity k:ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
    Complex.I • swap f (blockU f a)
  let Q := (rapidity k:ℂ) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)+
    Complex.I • swap f (blockV f b)
  have hL : s • L = c • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      (s*Complex.I) • swap f (blockU f a) := by
    simp only [L,smul_sub,smul_smul,hcs]
  have hQ : s • Q = pulse f (blockV f b) k := by
    simp only [Q,smul_add,smul_smul,hcs,pulse,c,s]
  have he := congrArg (fun w =>
    (c • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      (s*Complex.I) • swap f (blockU f a)).mulVec w) hv
  have hi := inverse_pulse f (blockU f a) k (StopProofs.blockU_unitary f a)
  have heProd : (c • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
      (s*Complex.I) • swap f (blockU f a))*tick f a b k =
      pulse f (blockV f b) k*((-Complex.I) • swap f 1) := by
    unfold tick
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [Matrix.mulVec_mulVec,heProd] at he
  have hScaled : s • L.mulVec (z • v) = s • (Q*((-Complex.I) • swap f 1)).mulVec v := by
    rw [← Matrix.smul_mulVec,hL]
    rw [← he]
    rw [← Matrix.smul_mulVec,← Matrix.smul_mul,hQ]
  ext i
  apply mul_left_cancel₀ hs
  exact congrFun hScaled i

end HarperSquare.ProveWalk
