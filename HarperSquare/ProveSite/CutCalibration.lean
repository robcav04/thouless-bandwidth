import HarperSquare.ProveSite.CutLink

/-! Proposition 5.3, Step 2: the directed-link cofactor and the simple
unitary perturbation formula give the endpoint product; reversal and
the specified forward endpoint row turn it into its probability. -/
noncomputable section
open scoped Topology
open Matrix Polynomial Filter
namespace HarperSquare.ProveSite

theorem cutAlpha_real (k : ℝ) : cutAlpha k=((Real.sin k/2:ℝ):ℂ) := by
  have h : Real.cos (k/2)*Real.sin (k/2)=Real.sin k/2 := by
    have hh := Real.sin_two_mul (k/2)
    rw [show 2*(k/2)=k by ring] at hh
    linarith
  change (Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)=_
  exact_mod_cast h

theorem cutAlpha_norm (k : ℝ) : ‖cutAlpha k‖=|Real.sin k|/2 := by
  rw [cutAlpha_real,Complex.norm_real,Real.norm_eq_abs,abs_div]
  norm_num

theorem cutAlpha_norm_pos (k : ℝ) (hk : Real.sin k≠0) : 0<‖cutAlpha k‖ := by
  rw [cutAlpha_norm]
  exact div_pos (abs_pos.mpr hk) (by norm_num)

theorem cutAlpha_norm_r (k : ℝ) (hk : Real.sin k≠0) :
    ‖cutAlpha k‖*‖r (rapidity k)‖=1 := by
  rw [cutAlpha_norm,(running_controls k hk).2.2.2]
  field_simp

theorem unit_phase_inverse_norm (f : Flux) (k : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    |phaseSlope f k z|=(‖deriv (D f (rapidity k)) z‖)⁻¹ := by
  have hp : phase z.arg=z := by
    simpa only [hz,Complex.ofReal_one,one_mul,phase] using Complex.norm_mul_exp_arg_mul_I z
  have hi : (Dtheta f (rapidity k) z).im=0 := by
    rw [← hp]
    exact StopProofs.Dtheta_real f (rapidity k) z.arg
      (fun a => prop6a_trace_real f (rapidity k) (phase a) (by simp [phase,Complex.norm_exp]))
  have he : Dtheta f (rapidity k) z=((Dtheta f (rapidity k) z).re:ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hh : |phaseSlope f k z|=‖(Dtheta f (rapidity k) z)⁻¹‖ := by
    rw [phaseSlope,he]
    simp [one_div]
  rw [hh,norm_inv,Dtheta,norm_mul,norm_mul,Complex.norm_I,hz,one_mul,one_mul]

theorem normalized_dot {ι : Type*} [Fintype ι] (ψ : ι → ℂ)
    (hn : ∑ j, ‖ψ j‖^2=1) : dotProduct (star ψ) ψ=1 := by
  simp only [dotProduct,Pi.star_apply]
  simp_rw [RowProofs.norm_square_complex]
  rw [← Complex.ofReal_sum,hn,Complex.ofReal_one]

theorem gauge_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E W T : Matrix ι ι ℂ) (hE : E.conjTranspose*E=1)
    (hT : E.conjTranspose*W*E=T) (ζ : ℂ) (ψ : ι → ℂ)
    (hψ : W.mulVec ψ=ζ • ψ) : T.mulVec (E.conjTranspose.mulVec ψ)=
      ζ • E.conjTranspose.mulVec ψ := by
  have hE' := mul_eq_one_comm.mp hE
  have hm : T*E.conjTranspose=E.conjTranspose*W := by
    rw [← hT,mul_assoc,hE',mul_one]
  rw [Matrix.mulVec_mulVec,hm,← Matrix.mulVec_mulVec,hψ,Matrix.mulVec_smul]

theorem gauge_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E W T : Matrix ι ι ℂ) (hE : E.conjTranspose*E=1)
    (hW : W.conjTranspose*W=1) (hT : E.conjTranspose*W*E=T) :
    T.conjTranspose*T=1 := by
  rw [← hT]
  apply RowProofs.product_unitary
  · exact RowProofs.product_unitary _ _
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hE) hW
  · exact hE

theorem positive_derivative_norm (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (z : ℂ) (hz : ‖z‖=1) (hr : (positiveCutTick f k).charpoly.eval z=0) :
    ‖(positiveCutTick f k).charpoly.derivative.eval z‖ =
      ‖cutAlpha k‖^f.q*‖deriv (D f (rapidity k)) z‖ := by
  have hzne : z≠0 := by intro h; simp [h] at hz
  rw [positive_chambers_derivative f k hk z hzne hr,norm_mul,norm_pow,norm_div,hz]
  congr 2
  have h := cutAlpha_norm_r k hk
  apply (div_eq_iff (norm_ne_zero_iff.mpr (running_controls k hk).2.1)).mpr
  simpa only [mul_comm] using h.symm

theorem positive_simple_root (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (z : ℂ) (hz : ‖z‖=1) (hr : (positiveCutTick f k).charpoly.eval z=0) :
    (positiveCutTick f k).charpoly.derivative.eval z≠0 ∧
      deriv (D f (rapidity k)) z≠0 := by
  have hm : z∈tickRoots f k 0 := by
    rw [positive_charpoly,cut_tied_charpoly f k hk] at hr
    simpa only [tickRoots,Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
  have ht := ((prop6a_simple f k 0 hk (by norm_num)).2 z hm).2.2
  have hD : deriv (D f (rapidity k)) z≠0 := by
    intro h
    apply ht
    simp [Dtheta,h]
  refine ⟨?_,hD⟩
  intro h
  have hh := positive_derivative_norm f k hk z hz hr
  rw [h,norm_zero] at hh
  exact (mul_ne_zero (pow_ne_zero _ (cutAlpha_norm_pos k hk).ne')
    (norm_ne_zero_iff.mpr hD)) hh.symm

/-- The cofactor is the directed-link perturbation matrix element. -/
theorem positive_slope_product (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (z : ℂ) (hz : ‖z‖=1) (hr : (positiveCutTick f k).charpoly.eval z=0)
    (hU : (positiveCutTick f k).conjTranspose*positiveCutTick f k=1)
    (ψ : EndVector f) (hψ : (positiveCutTick f k).mulVec ψ=z • ψ)
    (hn : dotProduct (star ψ) ψ=1) :
    (2*f.q:ℝ)/|Real.sin k| *|phaseSlope f k z|=
      ‖ψ (false,lastSite f)‖*‖ψ (false,firstSite f)‖ := by
  have hs := positive_simple_root f k hk z hz hr
  have hzne : z≠0 := by intro h; simp [h] at hz
  have hadj := unitary_simple_adjugate _ hU z hz hr hs.1 ψ hψ hn
    (false,lastSite f) (false,firstSite f)
  have hh := congrArg norm (hadj.symm.trans (positive_corner f k z hzne))
  simp only [norm_mul,norm_star,norm_pow,hz,one_pow,one_mul,Complex.norm_natCast] at hh
  rw [positive_derivative_norm f k hk z hz hr] at hh
  have hpow : ‖cutAlpha k‖^f.q=‖cutAlpha k‖^(f.q-1)*‖cutAlpha k‖ := by
    rw [← pow_succ]
    congr 1
    have := f.q_pos
    omega
  have hcancel : ‖cutAlpha k‖*‖deriv (D f (rapidity k)) z‖*
      ‖ψ (false,lastSite f)‖*‖ψ (false,firstSite f)‖=(f.q:ℝ) := by
    apply mul_left_cancel₀ (pow_ne_zero (f.q-1) (cutAlpha_norm_pos k hk).ne')
    rw [hpow] at hh
    linear_combination hh
  have hN : ‖deriv (D f (rapidity k)) z‖≠0 := norm_ne_zero_iff.mpr hs.2
  have hA : ‖cutAlpha k‖≠0 := (cutAlpha_norm_pos k hk).ne'
  have hprod : ‖ψ (false,lastSite f)‖*‖ψ (false,firstSite f)‖=
      (f.q:ℝ)/(‖cutAlpha k‖*‖deriv (D f (rapidity k)) z‖) := by
    apply (eq_div_iff (mul_ne_zero hA hN)).mpr
    linear_combination hcancel
  rw [hprod,unit_phase_inverse_norm f k z hz,cutAlpha_norm]
  have hsin : |Real.sin k|≠0 := abs_ne_zero.mpr hk
  field_simp [hN,hsin] <;> ring
/-- Proposition 5.3's specified forward-channel calibration, assembled
from the Schur link, first-order perturbation, reversal and endpoint row. -/
theorem forward_calibration (f : Flux) (k : ℝ) (hk : Real.sin k≠0)
    (ζ : ℂ) (ψ : EndVector f) (hψ : (reflectingTick f k).mulVec ψ=ζ • ψ)
    (hn : ∑ j, ‖ψ j‖^2=1) :
    (2*f.q:ℝ)/|Real.sin k| *|phaseSlope f k ζ|=‖ψ (false,firstSite f)‖^2 ∧
      ‖ψ (false,firstSite f)‖^2=endProbability f ψ := by
  obtain ⟨hr,hζ⟩ := normalized_end_eigenroot f k ζ ψ hψ hn
  obtain ⟨d,hd,hg⟩ := positive_cut_gauge f
  let E := siteGauge d
  let φ := E.conjTranspose.mulVec ψ
  have hE : E.conjTranspose*E=1 :=
    diagonal_unitary (fun j : Bool × Fin f.q => d j.2) (fun j => hd j.2)
  have hφ : (positiveCutTick f k).mulVec φ=ζ • φ :=
    gauge_mode E _ _ hE (hg k) ζ ψ hψ
  have hφnorm (b : Bool) (j : Fin f.q) : ‖φ (b,j)‖=‖ψ (b,j)‖ :=
    siteGauge_norm d hd ψ b j
  have hnφ : ∑ j, ‖φ j‖^2=1 := by
    convert hn using 1
    apply Finset.sum_congr rfl
    rintro ⟨b,j⟩ _
    rw [hφnorm]
  have hφne : φ≠0 := by intro hz; simp [hz] at hnφ
  have hrφ : (positiveCutTick f k).charpoly.eval ζ=0 := by rwa [positive_charpoly]
  have hU : (positiveCutTick f k).conjTranspose*positiveCutTick f k=1 :=
    gauge_unitary E _ _ hE (RowProofs.reflecting_unitary f k) (hg k)
  have hread := positive_slope_product f k hk ζ hζ hrφ hU φ hφ (normalized_dot φ hnφ)
  have hsym := positive_endpoint_moduli f k ζ (positive_simple_root f k hk ζ hζ hrφ).1
    φ hφ hφne
  have hrow := congrFun hψ (false,firstSite f)
  change (reflectingTick f k).mulVec ψ (false,⟨0,f.q_pos⟩)=ζ*ψ (false,firstSite f) at hrow
  rw [reflecting_forward_row] at hrow
  have hchannels : ‖ψ (true,firstSite f)‖=‖ψ (false,firstSite f)‖ := by
    have hh := congrArg norm hrow
    simpa only [norm_mul,norm_neg,Complex.norm_I,hζ,one_mul,firstSite] using hh
  rw [hsym,hφnorm,hφnorm,hchannels] at hread
  refine ⟨?_,forward_backward_probability f k ζ ψ hψ hn⟩
  simpa only [pow_two] using hread
/-- The unitary eigenbasis is built from the tick determinant identity,
using the opposite-wrap basis identification above. -/
theorem calibrated_cut_basis (f : Flux) (k : ℝ) (hk : Real.sin k≠0) :
    Nonempty (CutSpectralBasis f k) := by
  classical
  have hc := (prop6a_simple f k 0 hk (by norm_num)).1
  have hs (ζ : ℂ) (hζ : ζ∈tickRoots f k 0) :
      (reflectingTick f k).charpoly.eval ζ=0 ∧ ‖ζ‖=1 := by
    refine ⟨?_,((prop6a_simple f k 0 hk (by norm_num)).2 ζ hζ).1⟩
    rw [cut_tied_charpoly f k hk]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
      (Multiset.mem_toFinset.mp hζ)
  obtain ⟨mode,he,ho,hc⟩ := RowProofs.finite_unitary_modes (reflectingTick f k)
    (RowProofs.reflecting_unitary f k) (tickRoots f k 0) (by simpa using hc) hs
  exact ⟨⟨mode,he,ho,hc⟩⟩

theorem cut_basis_mode_norm (f : Flux) (k : ℝ) (E : CutSpectralBasis f k)
    (ζ : ℂ) (hζ : ζ∈tickRoots f k 0) : ∑ i, ‖E.mode ζ i‖^2=1 := by
  have hh : dotProduct (star (E.mode ζ)) (E.mode ζ)=1 := by
    simpa only [ite_true] using E.orthonormal ζ hζ ζ hζ
  have hc : ((∑ i, ‖E.mode ζ i‖^2:ℝ):ℂ)=1 := by
    rw [Complex.ofReal_sum]
    simpa only [← RowProofs.norm_square_complex,dotProduct,Pi.star_apply] using hh
  exact_mod_cast hc

/-- Completeness is evaluated at the specified forward endpoint. -/
theorem forward_probability_complete (f : Flux) (k : ℝ) (E : CutSpectralBasis f k) :
    ∑ ζ∈tickRoots f k 0, ‖E.mode ζ (false,firstSite f)‖^2=1 := by
  classical
  let i₀ := (false,firstSite f)
  have hpair (v : EndVector f) : dotProduct (star v) (Pi.single i₀ 1)=star (v i₀) := by simp
  have hh := congrFun (E.complete (Pi.single i₀ 1)) i₀
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hpair,Pi.single_eq_same] at hh
  simp_rw [RowProofs.norm_square_complex] at hh
  rw [← Complex.ofReal_sum] at hh
  exact_mod_cast hh

theorem calibrated_running_scan (f : Flux) (k : ℝ) (hk : Real.sin k≠0) : R f k 0=1 := by
  classical
  obtain ⟨E⟩ := calibrated_cut_basis f k hk
  rw [R,if_neg hk,runningR,Finset.mul_sum]
  calc
    _ = ∑ ζ∈tickRoots f k 0, ‖E.mode ζ (false,firstSite f)‖^2 := by
      apply Finset.sum_congr rfl
      intro ζ hζ
      exact (forward_calibration f k hk ζ (E.mode ζ) (E.eigen ζ hζ)
        (cut_basis_mode_norm f k E ζ hζ)).1
    _ = 1 := forward_probability_complete f k E

/-- Proposition 5.3: continue the calibrated constant scan through the
stops and integrate over one momentum turn. -/
theorem calibrated_zero_scan (f : Flux) : ∀ k, R f k 0=1 := by
  intro k
  by_cases hk : Real.sin k=0
  · exact running_constant_at_stop f 0 1 (calibrated_running_scan f) k hk
  · exact calibrated_running_scan f k hk

theorem calibrated_zero_time (f : Flux) :
    (∫ k in (0:ℝ)..2*Real.pi, R f k 0)=2*Real.pi := by
  simp_rw [calibrated_zero_scan f]
  simp
end HarperSquare.ProveSite




