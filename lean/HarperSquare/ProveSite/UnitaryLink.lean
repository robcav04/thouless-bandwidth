import HarperSquare.ProveSite.CutTick

/-! Proposition 5.3, Step 2: first-order perturbation at a simple
unitary eigenvalue. Differentiate the polynomial adjugate identity;
the left eigenvector is the conjugate of the normalized right one. -/
noncomputable section
open Matrix Polynomial Module
namespace HarperSquare.ProveSite
theorem complex_pencil_derivative_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ[X]) :
    (A*B).map Polynomial.derivative = A.map Polynomial.derivative*B + A*B.map Polynomial.derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem complex_pencil_adjugate_action {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (e : ℂ) (v : ι → ℂ) (hv : M.mulVec v = e • v) :
    (e • (1 : Matrix ι ι ℂ)-M).adjugate.mulVec v =
      M.charpoly.derivative.eval e • v := by
  let C := Matrix.charmatrix M
  let A := e • (1 : Matrix ι ι ℂ)-M
  have hCd : C.map Polynomial.derivative = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C]
    · simp [C, hij]
  have hdiag : (M.charpoly • (1 : Matrix ι ι ℂ[X])).map Polynomial.derivative =
      M.charpoly.derivative • (1 : Matrix ι ι ℂ[X]) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hd := congrArg (fun N : Matrix ι ι ℂ[X] => N.map Polynomial.derivative)
    (Matrix.adjugate_mul C)
  change (C.adjugate*C).map Polynomial.derivative =
    (M.charpoly • (1 : Matrix ι ι ℂ[X])).map Polynomial.derivative at hd
  rw [complex_pencil_derivative_mul, hCd, Matrix.mul_one, hdiag] at hd
  let ev := Polynomial.evalRingHom e
  have hCe : C.map ev = A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [C, A, ev]
    · simp [C, A, ev, hij]
  have hAe : C.adjugate.map ev = A.adjugate := by
    simpa only [RingHom.mapMatrix_apply, hCe] using RingHom.map_adjugate ev C
  have hde : (M.charpoly.derivative • (1 : Matrix ι ι ℂ[X])).map ev =
      M.charpoly.derivative.eval e • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [ev, hij]
  have he := congrArg ev.mapMatrix hd
  change (C.adjugate.map Polynomial.derivative*C+C.adjugate).map ev =
    (M.charpoly.derivative • (1 : Matrix ι ι ℂ[X])).map ev at he
  rw [← RingHom.mapMatrix_apply, map_add, map_mul] at he
  simp only [RingHom.mapMatrix_apply] at he
  rw [hCe, hAe, hde] at he
  have hAv : A.mulVec v = 0 := by
    simp only [A, sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
  have h := congrArg (fun N : Matrix ι ι ℂ => N.mulVec v) he
  simpa only [add_mulVec, ← mulVec_mulVec, hAv, mulVec_zero, zero_add, smul_mulVec, one_mulVec] using h

theorem complex_simple_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (e : ℂ)
    (hd : M.charpoly.derivative.eval e ≠ 0) (v : ι → ℂ)
    (hv : M.mulVec v = e • v) (hvn : v ≠ 0)
    (u : ι → ℂ) (hu : M.mulVec u = e • u) : ∃ c : ℂ, c • v = u := by
  have hm : M.charpoly.rootMultiplicity e ≤ 1 := by
    by_contra hh
    have hb := (one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).mp (by omega : 1 < M.charpoly.rootMultiplicity e)
    exact hd hb.2
  let V := Module.End.eigenspace M.toLin' e
  let vv : V := ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
  have hvv : vv ≠ 0 := fun hz => hvn (congrArg Subtype.val hz)
  let : Nontrivial V := nontrivial_of_ne vv 0 hvv
  have hdim : Module.finrank ℂ V ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le M.toLin' e
    rw [Matrix.charpoly_toLin'] at h
    exact h.trans hm
  have hdim' : Module.finrank ℂ V = 1 := by
    have hp : 0 < Module.finrank ℂ V := Module.finrank_pos
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' vv hvv).mp hdim'
    (⟨u, Module.End.mem_eigenspace_iff.mpr hu⟩ : V)
  exact ⟨c, congrArg Subtype.val hc⟩

theorem unitary_left_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W.conjTranspose*W=1) (ζ : ℂ) (hζ : ‖ζ‖=1)
    (ψ : ι → ℂ) (hψ : W.mulVec ψ=ζ • ψ) :
    W.transpose.mulVec (star ψ)=ζ • star ψ := by
  have hn : ζ≠0 := by intro hz; simp [hz] at hζ
  have hh := congrArg (fun v => W.conjTranspose.mulVec v) hψ
  rw [Matrix.mulVec_mulVec,hW,Matrix.one_mulVec,Matrix.mulVec_smul] at hh
  have he : W.conjTranspose.mulVec ψ=ζ⁻¹ • ψ := by
    calc
      _ = ζ⁻¹ • (ζ • W.conjTranspose.mulVec ψ) := by simp [smul_smul,hn]
      _ = ζ⁻¹ • ψ := by rw [← hh]
  have hc := congrArg (fun v => star v) he
  rw [Matrix.star_mulVec] at hc
  simp only [conjTranspose_conjTranspose,star_smul,star_inv₀,
    RowProofs.star_eq_inv_of_norm_one ζ hζ,inv_inv] at hc
  simpa only [Matrix.mulVec_transpose] using hc

/-- The matrix element governing a directed rank-one perturbation is
the normalized right/left eigenvector product. -/
theorem unitary_simple_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W.conjTranspose*W=1) (ζ : ℂ) (hζ : ‖ζ‖=1)
    (hroot : W.charpoly.eval ζ=0) (hd : W.charpoly.derivative.eval ζ≠0)
    (ψ : ι → ℂ) (hψ : W.mulVec ψ=ζ • ψ)
    (hn : dotProduct (star ψ) ψ=1) (i j : ι) :
    (ζ • (1 : Matrix ι ι ℂ)-W).adjugate i j =
      W.charpoly.derivative.eval ζ*ψ i*star (ψ j) := by
  let A := ζ • (1 : Matrix ι ι ℂ)-W
  have hdet : A.det=0 := by
    simpa only [A,Matrix.eval_charpoly,Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] using hroot
  have hne : ψ≠0 := by intro hz; simp [hz] at hn
  have hleft := unitary_left_eigen W hW ζ hζ ψ hψ
  have hleftne : star ψ≠0 := star_ne_zero.mpr hne
  have hder : W.transpose.charpoly.derivative.eval ζ≠0 := by
    simpa only [Matrix.charpoly_transpose] using hd
  have hker : A.adjugate*A=0 := by simpa [hdet] using Matrix.adjugate_mul A
  have hm : A.adjugate*W=ζ • A.adjugate := by
    dsimp only [A] at hker
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] at hker
    exact (sub_eq_zero.mp hker).symm
  have hrow : W.transpose.mulVec (fun k => A.adjugate i k)=
      ζ • (fun k => A.adjugate i k) := by
    funext k
    have hh := congrArg (fun N : Matrix ι ι ℂ => N i k) hm
    simpa only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Matrix.mul_apply,
      Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  obtain ⟨c,hc⟩ := complex_simple_eigenvectors W.transpose ζ hder
    (star ψ) hleft hleftne _ hrow
  have hdot := congrArg (fun v => dotProduct v ψ) hc
  simp only [smul_dotProduct,smul_eq_mul,hn,mul_one] at hdot
  change c=A.adjugate.mulVec ψ i at hdot
  rw [complex_pencil_adjugate_action W ζ ψ hψ] at hdot
  have hj := congrFun hc j
  change c*star (ψ j)=A.adjugate i j at hj
  rw [← hj,hdot]
  rfl

/-- Simplicity and an involutive symmetry equate paired coordinate moduli.
This is the reversal/channel-exchange step of Proposition 5.3. -/
theorem simple_involution_moduli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (ζ : ℂ) (hd : W.charpoly.derivative.eval ζ≠0)
    (ψ : ι → ℂ) (hψ : W.mulVec ψ=ζ • ψ) (hne : ψ≠0)
    (σ : ι → ι) (hσ : Function.Involutive σ)
    (hsym : W.mulVec (ψ ∘ σ)=ζ • (ψ ∘ σ)) :
    ∀ i, ‖ψ (σ i)‖=‖ψ i‖ := by
  obtain ⟨c,hc⟩ := complex_simple_eigenvectors W ζ hd ψ hψ hne _ hsym
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hci := congrFun hc i
  have hcs := congrFun hc (σ i)
  change c*ψ i=ψ (σ i) at hci
  change c*ψ (σ i)=ψ (σ (σ i)) at hcs
  have hsquare : c*c=1 := by
    apply mul_right_cancel₀ hi
    calc
      c*c*ψ i = c*(c*ψ i) := by ring
      _ = c*ψ (σ i) := by rw [hci]
      _ = ψ i := by simpa only [hσ i] using hcs
      _ = 1*ψ i := by ring
  have hcunit : ‖c‖=1 := by
    have hh := congrArg norm hsquare
    rw [norm_mul,norm_one] at hh
    nlinarith [norm_nonneg c]
  intro j
  have hj := congrArg norm (congrFun hc j)
  change ‖c*ψ j‖=‖ψ (σ j)‖ at hj
  rw [norm_mul,hcunit,one_mul] at hj
  exact hj.symm
end HarperSquare.ProveSite



