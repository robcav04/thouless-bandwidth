import HarperSquare.Clock
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Field.Periodic

/-! Proposition 4.1 Step 3: analytic continuation preserves the
first-order stopped slope. A sheet fixed after one turn would give a
periodic real component with a simple zero at the stop and no zero in
the open turn, which is impossible. Thus the two analytic sheets exchange.
This is stopped continuation, not an elliptic phase parametrization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Set Filter
namespace HarperSquare.TransferSteps

/-- Proposition 4.1 Step 3: the displayed cosine increases on the
first half-turn and decreases on the second, since 1+x cos(k)>0. -/
theorem cosine_halfturns (x : ℝ) (hx : |x|<1) :
    StrictMonoOn (fun k : ℝ => x/2*Real.sin k^2-Real.cos k) (Icc 0 Real.pi) ∧
    StrictAntiOn (fun k : ℝ => x/2*Real.sin k^2-Real.cos k) (Icc Real.pi (2*Real.pi)) := by
  let F : ℝ → ℝ := fun k => x/2*Real.sin k^2-Real.cos k
  have hd (k : ℝ) : HasDerivAt F ((1+x*Real.cos k)*Real.sin k) k := by
    convert (((Real.hasDerivAt_sin k).pow 2).const_mul (x/2)).sub (Real.hasDerivAt_cos k) using 1
    <;> dsimp [F] <;> ring
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hb (k : ℝ) : 0<1+x*Real.cos k := by
    have hh : |x*Real.cos k|≤|x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one k)
    linarith [(abs_le.mp hh).1]
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro k hk
    rw [interior_Icc] at hk
    rw [(hd k).deriv]
    exact mul_pos (hb k) (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro k hk
    rw [interior_Icc] at hk
    rw [(hd k).deriv]
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0<2*Real.pi-k by linarith [hk.2])
      (show 2*Real.pi-k<Real.pi by linarith [hk.1])
    rw [Real.sin_two_pi_sub] at hs
    exact mul_neg_of_pos_of_neg (hb k) (by linarith)

/-- The displayed cosine relation never returns to its stopped value
inside a momentum turn. Equivalently the phase's real part is nonzero. -/
theorem half_root_real_ne_zero (x k : ℝ) (hx : |x|<1)
    (hk : k∈Ioo 0 (2*Real.pi)) (z : ℂ) (hz : ‖z‖=1)
    (hp : z^4+((2*Real.cos k-x*Real.sin k^2:ℝ):ℂ)*z^2+1=0) : z.re≠0 := by
  have hF : 0<2-2*Real.cos k+x*Real.sin k^2 := by
    obtain ⟨hm,ha⟩ := cosine_halfturns x hx
    by_cases hh : k≤Real.pi
    · have he := hm ⟨le_rfl,Real.pi_pos.le⟩ ⟨hk.1.le,hh⟩ hk.1
      simp only [Real.sin_zero,Real.cos_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub] at he
      linarith
    · have he := ha ⟨(le_of_not_ge hh),hk.2.le⟩
        ⟨by linarith [Real.pi_pos],le_rfl⟩ hk.2
      simp only [Real.sin_two_pi,Real.cos_two_pi,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub] at he
      linarith
  intro hre
  have hnorm : z.im^2=1 := by
    have hh : z.re^2+z.im^2=1 := by
      simpa only [Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow,pow_two,one_mul] using
        (Complex.normSq_eq_norm_sq z)
    nlinarith
  have hz2 : z^2=(-1:ℂ) := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hre] <;> nlinarith
  have hz4 : z^4=(1:ℂ) := by rw [show 4=2*2 from rfl,pow_mul,hz2]; norm_num
  rw [hz4,hz2] at hp
  have hcomplex : ((2*Real.cos k-x*Real.sin k^2:ℝ):ℂ)=2 := by linear_combination -hp
  have hh : 2*Real.cos k-x*Real.sin k^2=2 := by exact_mod_cast hcomplex
  linarith

theorem periodic_stop_derivative (f : ℝ → ℝ) (T v : ℝ) (hT : 0<T)
    (hc : Continuous f) (hp : Function.Periodic f T) (h0 : f 0=0)
    (hn : ∀ k∈Ioo 0 T, f k≠0) (hd : HasDerivAt f v 0) : v=0 := by
  have hmid : T/2∈Ioo 0 T := ⟨by linarith,by linarith⟩
  rcases lt_or_gt_of_ne (hn (T/2) hmid) with hm | hm
  · have hsign : ∀ k∈Ioo 0 T, f k<0 := by
      intro k hk
      by_contra hh
      have hkpos : 0<f k := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm (hn k hk))
      obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hmid hk hc.continuousOn
        (show (0:ℝ)∈Icc (f (T/2)) (f k) from ⟨hm.le,hkpos.le⟩)
      exact hn u hu he
    have hmax : IsLocalMax f 0 := by
      apply Filter.Eventually.of_forall
      intro k
      obtain ⟨u,hu,he⟩ := hp.exists_mem_Ico₀ hT k
      rw [he,h0]
      by_cases h : u=0
      · simp [h,h0]
      · exact (hsign u ⟨lt_of_le_of_ne hu.1 (Ne.symm h),hu.2⟩).le
    exact hmax.hasDerivAt_eq_zero hd
  · have hsign : ∀ k∈Ioo 0 T, 0<f k := by
      intro k hk
      by_contra hh
      have hkneg : f k<0 := lt_of_le_of_ne (le_of_not_gt hh) (hn k hk)
      obtain ⟨u,hu,he⟩ := isPreconnected_Ioo.intermediate_value hk hmid hc.continuousOn
        (show (0:ℝ)∈Icc (f k) (f (T/2)) from ⟨hkneg.le,hm.le⟩)
      exact hn u hu he
    have hmin : IsLocalMin f 0 := by
      apply Filter.Eventually.of_forall
      intro k
      obtain ⟨u,hu,he⟩ := hp.exists_mem_Ico₀ hT k
      rw [he,h0]
      by_cases h : u=0
      · simp [h,h0]
      · exact (hsign u ⟨lt_of_le_of_ne hu.1 (Ne.symm h),hu.2⟩).le
    exact hmin.hasDerivAt_eq_zero hd

/-- The two continued positive branches exchange on one turn and
close on two. The real-component nonvanishing is supplied by the
monotonic cosine relation in Proposition 4.1 Step 3. -/
theorem two_sheet_circuit (f : Flux) (t : ℝ) (hq : f.q=2)
    (C : IncreasingBranches f t)
    (hE : ∀ e : ℝ, (P f).eval e=t → e≠0)
    (hRe : ∀ j k, k∈Ioo 0 (2*Real.pi) → (C.z j k).re≠0) :
    (∀ j, C.monodromy j≠j) ∧
      (∀ j k, C.z j (k+4*Real.pi)=C.z j k) := by
  have hfix (j : Fin f.q) : C.monodromy j≠j := by
    intro hj
    obtain ⟨e,he,hz,hd,-⟩ := C.zero_stop j
    have hzero : (C.z j 0).re=0 := by rcases hz with hz | hz <;> simp [hz]
    have hdr : HasDerivAt (fun k => (C.z j k).re) (e/4) 0 := by
      simpa [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have hp : Function.Periodic (fun k => (C.z j k).re) (2*Real.pi) := by
      intro k
      change (C.z j (k+2*Real.pi)).re=(C.z j k).re
      rw [C.turn_z,hj]
    have hh := periodic_stop_derivative _ _ _ (by positivity)
      (continuous_iff_continuousAt.mpr (fun k => Complex.continuous_re.continuousAt.comp
        (C.analytic_z j k).continuousAt)) hp hzero (hRe j) hdr
    exact hE e he (by linarith)
  refine ⟨hfix,?_⟩
  have htwo (j : Fin f.q) : C.monodromy (C.monodromy j)=j := by
    apply Fin.ext
    have hj := j.isLt
    have hj' := (C.monodromy j).isLt
    have hj'' := (C.monodromy (C.monodromy j)).isLt
    have hn : (C.monodromy j).val≠j.val := fun h => hfix j (Fin.ext h)
    have hn' : (C.monodromy (C.monodromy j)).val≠(C.monodromy j).val :=
      fun h => hfix (C.monodromy j) (Fin.ext h)
    omega
  intro j k
  rw [show k+4*Real.pi=(k+2*Real.pi)+2*Real.pi by ring,C.turn_z,C.turn_z,htwo]

end HarperSquare.TransferSteps
