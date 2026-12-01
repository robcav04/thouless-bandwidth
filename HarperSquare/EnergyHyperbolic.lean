import HarperSquare.EnergyAnalysis
noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace HarperSquare

end HarperSquare
noncomputable section
open Polynomial Matrix Set
namespace HarperSquare
theorem phase_pair (a : ℝ) : phase a + (phase a)⁻¹ = 2*(Real.cos a:ℂ) := by
  have hinv : (phase a)⁻¹ = phase (-a) := by simp [phase, Complex.exp_neg]
  rw [hinv]
  unfold phase
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp
  ring

theorem Hblock_hermitian (f : Flux) (a b : ℝ) : (Hblock f a b).IsHermitian := by
  simpa only [Hblock, conjTranspose_add, add_assoc] using
    isHermitian_add_transpose_self (blockU f a + blockV f b)

theorem level_splits_of_chambers (f : Flux)
    (hc : ∀ a b E : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-phase ((f.q:ℝ)*b)-
        (phase ((f.q:ℝ)*b))⁻¹)
    (x : ℝ) (hx : x ∈ band) : (P f-C (4*x)).Splits := by
  classical
  let a := Real.arccos x
  have hcos : Real.cos a = x := Real.cos_arccos hx.1.le hx.2.le
  have hphase : phase a + (phase a)⁻¹ = 2*(x:ℂ) := by rw [phase_pair, hcos]
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
  have hwrap : (f.q:ℝ)*(a/f.q) = a := by field_simp
  have hval (E : ℝ) : (Hblock f a (a/f.q)).charpoly.eval (E:ℂ) =
      ((P f-C (4*x)).map Complex.ofRealHom).eval (E:ℂ) := by
    rw [hc, hwrap]
    have hm : ((P f-C (4*x)).map Complex.ofRealHom).eval (E:ℂ) =
        (((P f-C (4*x)).eval E:ℝ):ℂ) := by
      simpa only [Complex.ofRealHom_eq_coe] using
        (eval_map_apply (p := P f-C (4*x)) Complex.ofRealHom E)
    rw [hm]
    simp only [eval_sub, eval_C,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -2*hphase
  have heq : (Hblock f a (a/f.q)).charpoly = (P f-C (4*x)).map Complex.ofRealHom := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro z ⟨E, rfl⟩
    exact hval E
  let hh := Hblock_hermitian f a (a/f.q)
  let R : ℝ[X] := ∏ i, (X-C (hh.eigenvalues i))
  have hR : R.map Complex.ofRealHom = (Hblock f a (a/f.q)).charpoly := by
    rw [hh.charpoly_eq]
    simp only [R, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      Complex.ofRealHom_eq_coe]
    rfl
  have hpR : P f-C (4*x) = R := Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    (heq.symm.trans hR.symm)
  rw [hpR]
  exact Splits.prod fun i _ => Splits.X_sub_C _
end HarperSquare
