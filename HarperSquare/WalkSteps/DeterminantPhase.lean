import HarperSquare.StopProofs.JointEnumeration
import HarperSquare.StopProofs.TransferCalculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! §3.2, after (3.4): differentiate the product of the local
eigenvalues, which is the constant determinant one. -/
noncomputable section
open scoped Topology
open Filter Matrix Polynomial
namespace HarperSquare.WalkSteps

lemma zero_log_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ → ℂ) (a : ι → ℂ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (z i) (Complex.I*z i t*a i) t)
    (hp : (fun v => ∏ i, z i v) =ᶠ[𝓝 t] (fun _ => (1:ℂ))) :
    ∑ i, a i = 0 := by
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i)
  have hzero := (hprod.congr_of_eventuallyEq hp.symm).unique (hasDerivAt_const t (1:ℂ))
  have hp0 : (∏ i, z i t)=1 := hp.self_of_nhds
  have hterm (i : ι) :
      (∏ j ∈ Finset.univ.erase i, z j t) • (Complex.I*z i t*a i) = Complex.I*a i := by
    simp only [smul_eq_mul]
    calc
      _ = Complex.I*a i*((∏ j ∈ Finset.univ.erase i, z j t)*z i t) := by ring
      _ = _ := by rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), hp0, mul_one]
  simp only [hterm, ← Finset.mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero

lemma local_root_derivative (f : Flux) (u : ℂ) (z : ℝ → ℂ) (t : ℝ)
    (hz : z t ≠ 0) (ha : AnalyticAt ℝ z t)
    (hD : Dtheta f u (z t) ≠ 0)
    (hl : (fun v => D f u (z v)) =ᶠ[𝓝 t] (fun v => (v:ℂ))) :
    HasDerivAt z (Complex.I*z t*(1/Dtheta f u (z t))) t := by
  have hd := ha.differentiableAt.hasDerivAt
  have h := ((StopProofs.D_z_analytic f u (z t) hz).differentiableAt.hasDerivAt).comp t hd
  have he := (h.congr_of_eventuallyEq hl.symm).unique (hasDerivAt_id t).ofReal_comp
  norm_num only [Complex.ofReal_one] at he
  have hd0 : deriv (D f u) (z t) ≠ 0 := by
    intro hn
    exact hD (by simp [Dtheta, hn])
  convert hd using 1
  dsimp [Dtheta]
  field_simp [Complex.I_ne_zero, hz, hd0]
  linear_combination -he

/-- Product of a complete simple local enumeration equals the matrix determinant. -/
lemma full_root_product {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ι → ℂ)
    (hi : Function.Injective z) (hr : ∀ i, A.charpoly.eval (z i)=0)
    (hc : Fintype.card ι=Fintype.card n) : (∏ i, z i)=A.det := by
  have he := StopProofs.polynomial_roots_eq_image A.charpoly (Matrix.charpoly_monic _).ne_zero z hi hr
    (by simpa only [Matrix.charpoly_natDegree_eq_dim] using hc.symm)
  have hcard : A.charpoly.roots.toFinset.card=A.charpoly.roots.card := by
    rw [he, Finset.card_image_of_injective _ hi, Finset.card_univ,
      ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, hc]
  have hn := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard
  rw [Matrix.det_eq_prod_roots_charpoly]
  calc
    (∏ i, z i) = ∏ w ∈ A.charpoly.roots.toFinset, w := by
      rw [he, Finset.prod_image (fun i _ j _ h => hi h)]
    _ = A.charpoly.roots.prod := by
      change (A.charpoly.roots.dedup.map id).prod = _
      rw [hn.dedup]
      exact congrArg Multiset.prod (Multiset.map_id _)

end HarperSquare.WalkSteps
