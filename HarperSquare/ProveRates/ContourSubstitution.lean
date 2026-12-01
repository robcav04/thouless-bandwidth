import HarperSquare.LayerProofs.CoefficientJet
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Finset
namespace HarperSquare.Preprint

-- Proposition 8.2 Step 1: a Laurent derivative has zero residue.  In the
-- numerator of A(x)/x^n this is the Euler coefficient identity below.
lemma complexCoeff_euler (A : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (n : ℕ) :
    complexCoeff (fun z => z*deriv A z) n = (n:ℂ)*complexCoeff A n := by
  by_cases hn : n = 0
  · subst n
    simp [complexCoeff]
  have hn1 : 1 ≤ n := by omega
  have hder : iteratedDeriv n (fun z => z*deriv A z) 0 = (n:ℂ)*iteratedDeriv n A 0 := by
    have hid : ContDiffAt ℂ n (fun z : ℂ => z) 0 := analyticAt_id.contDiffAt
    rw [iteratedDeriv_fun_mul hid (ha.deriv.contDiffAt (n := n))]
    rw [sum_eq_single 1]
    · have he : n-1+1 = n := Nat.sub_add_cancel hn1
      have hh : iteratedDeriv (n-1) (deriv A) 0 = iteratedDeriv n A 0 := by
        rw [← iteratedDeriv_succ',he]
      simp only [iteratedDeriv_fun_id_zero,ite_true,Nat.choose_one_right,
        mul_one,hh]
    · intro i hi hi1
      simp only [iteratedDeriv_fun_id_zero,ite_eq_right hi1,mul_zero,zero_mul]
    · intro hh
      exact (hh (mem_range.mpr (by omega))).elim
  unfold complexCoeff
  rw [hder]
  ring

lemma complexCoeff_laurent_derivative (A : ℂ → ℂ) (ha : AnalyticAt ℂ A 0) (n : ℕ) :
    complexCoeff (fun z => z*deriv A z-(n:ℂ)*A z) n = 0 := by
  have hE : AnalyticAt ℂ (fun z => z*deriv A z) 0 := analyticAt_id.mul ha.deriv
  have hA : AnalyticAt ℂ (fun z => (n:ℂ)*A z) 0 := analyticAt_const.mul ha
  have hs : complexCoeff (fun z => z*deriv A z-(n:ℂ)*A z) n =
      complexCoeff (fun z => z*deriv A z) n-complexCoeff (fun z => (n:ℂ)*A z) n := by
    unfold complexCoeff
    rw [iteratedDeriv_fun_sub hE.contDiffAt hA.contDiffAt,sub_div]
  rw [hs,complexCoeff_euler A ha n,LayerProofs.complexCoeff_const_mul,sub_self]

lemma complexCoeff_pow_mul_lt (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (m n : ℕ) (hn : n < m) : complexCoeff (fun z => z^m*H z) n = 0 := by
  have hP : AnalyticAt ℂ (fun z : ℂ => z^m) 0 := analyticAt_id.pow m
  have hd : iteratedDeriv n (fun z => z^m*H z) 0 = 0 := by
    rw [iteratedDeriv_fun_mul (hP.contDiffAt (n := n)) (hH.contDiffAt (n := n))]
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
    simp only [iteratedDeriv_fun_pow_zero,ite_eq_right him,Nat.cast_zero,mul_zero,zero_mul]
  simp only [complexCoeff,hd,zero_div]

lemma complexCoeff_power (n : ℕ) : complexCoeff (fun z : ℂ => z^n) n = 1 := by
  simp [complexCoeff,Nat.descFactorial_self,Nat.factorial_ne_zero]

def pullbackMonomial (L : ℂ → ℂ) (m n : ℕ) (z : ℂ) : ℂ :=
  z^m*(L z+z*deriv L z)/L z^(n+1-m)

lemma pullbackMonomial_analytic (L : ℂ → ℂ) (hL : AnalyticAt ℂ L 0)
    (h0 : L 0 ≠ 0) (m n : ℕ) : AnalyticAt ℂ (pullbackMonomial L m n) 0 := by
  exact ((analyticAt_id.pow m).mul (hL.add (analyticAt_id.mul hL.deriv))).div
    (hL.pow _) (pow_ne_zero _ h0)

lemma pullbackMonomial_top (L : ℂ → ℂ) (hL : AnalyticAt ℂ L 0)
    (h0 : L 0 ≠ 0) (n : ℕ) : complexCoeff (pullbackMonomial L n n) n = 1 := by
  have hH : AnalyticAt ℂ (fun z => deriv L z/L z) 0 := hL.deriv.div hL h0
  have he : pullbackMonomial L n n =ᶠ[𝓝 (0:ℂ)]
      (fun z => z^n+z^(n+1)*(deriv L z/L z)) := by
    filter_upwards [hL.continuousAt.eventually_ne h0] with z hz
    dsimp only [pullbackMonomial]
    rw [show n+1-n = 1 by omega,pow_one,pow_succ]
    field_simp [hz] <;> ring
  have hc : complexCoeff (pullbackMonomial L n n) n =
      complexCoeff (fun z => z^n+z^(n+1)*(deriv L z/L z)) n := by
    unfold complexCoeff
    rw [he.iteratedDeriv_eq]
  have hP : AnalyticAt ℂ (fun z : ℂ => z^n) 0 := analyticAt_id.pow n
  have hQ : AnalyticAt ℂ (fun z : ℂ => z^(n+1)*(deriv L z/L z)) 0 :=
    (analyticAt_id.pow (n+1)).mul hH
  rw [hc,LayerProofs.complexCoeff_add (fun z : ℂ => z^n)
    (fun z => z^(n+1)*(deriv L z/L z)) hP hQ,complexCoeff_power,
    complexCoeff_pow_mul_lt _ hH (n+1) n (by omega),add_zero]

lemma pullbackMonomial_lower (L : ℂ → ℂ) (hL : AnalyticAt ℂ L 0)
    (h0 : L 0 ≠ 0) (m n : ℕ) (hmn : m < n) :
    complexCoeff (pullbackMonomial L m n) n = 0 := by
  let A : ℂ → ℂ := fun z => z^m/L z^(n-m)
  have hA : AnalyticAt ℂ A 0 := (analyticAt_id.pow m).div (hL.pow _) (pow_ne_zero _ h0)
  have he : (fun z => -((n-m:ℕ):ℂ)*pullbackMonomial L m n z) =ᶠ[𝓝 (0:ℂ)]
      (fun z => z*deriv A z-(n:ℂ)*A z) := by
    filter_upwards [hL.eventually_analyticAt,hL.continuousAt.eventually_ne h0] with z hz hzne
    have hd := ((hasDerivAt_pow m z).div (hz.differentiableAt.hasDerivAt.pow (n-m))
      (pow_ne_zero _ hzne)).deriv
    change deriv A z = _ at hd
    rw [hd]
    dsimp only [A,pullbackMonomial]
    simp only [Pi.pow_apply]
    have hpred : L z^(n-m-1) = L z^(n-m)/L z := by
      apply (eq_div_iff hzne).mpr
      rw [mul_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n-m)]
    rw [hpred]
    have hnm : (n:ℂ) = (m:ℂ)+((n-m:ℕ):ℂ) := by
      exact_mod_cast (Nat.add_sub_of_le hmn.le).symm
    have hexp : n+1-m = (n-m)+1 := by omega
    rw [hnm,hexp]
    by_cases hm : m = 0
    · subst m
      simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,pow_zero,zero_div,sub_zero]
      field_simp [hzne] <;> ring
    · have hx : z*z^(m-1) = z^m := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [← hx]
      field_simp [hzne] <;> ring
  have hc : -((n-m:ℕ):ℂ)*complexCoeff (pullbackMonomial L m n) n = 0 := by
    rw [← LayerProofs.complexCoeff_const_mul]
    change complexCoeff (fun z => -((n-m:ℕ):ℂ)*pullbackMonomial L m n z) n = _
    have hh : complexCoeff (fun z => -((n-m:ℕ):ℂ)*pullbackMonomial L m n z) n =
        complexCoeff (fun z => z*deriv A z-(n:ℂ)*A z) n := by
      unfold complexCoeff
      rw [he.iteratedDeriv_eq]
    rw [hh,complexCoeff_laurent_derivative A hA n]
  exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (by exact_mod_cast Nat.sub_pos_of_lt hmn |>.ne'))

lemma complexCoeff_finsetSum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ S, AnalyticAt ℂ (F i) 0) (n : ℕ) :
    complexCoeff (fun z => ∑ i ∈ S, F i z) n = ∑ i ∈ S, complexCoeff (F i) n := by
  unfold complexCoeff
  rw [iteratedDeriv_fun_sum (fun i hi => (hF i hi).contDiffAt),Finset.sum_div]

def normalizedPullback (G L : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  G (z*L z)*(L z+z*deriv L z)/L z^(n+1)

lemma normalizedPullback_coefficient (G L : ℂ → ℂ) (hG : AnalyticAt ℂ G 0)
    (hL : AnalyticAt ℂ L 0) (h0 : L 0 ≠ 0) (n : ℕ) :
    complexCoeff (normalizedPullback G L n) n = complexCoeff G n := by
  -- Proposition 8.2 Step 1, contour substitution at a simple zero:
  -- expand its finite Laurent principal part. Every derivative term has
  -- zero residue; only the coefficient of C^(-1) survives the pullback.
  obtain ⟨R,hR,hRe⟩ := hG.exists_eventuallyEq_sum_add_pow_mul (n+1)
  have hm : AnalyticAt ℂ (fun z : ℂ => z*L z) 0 := analyticAt_id.mul hL
  have ht : Tendsto (fun z : ℂ => z*L z) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using hm.continuousAt.tendsto
  let P : ℂ → ℂ := fun z => ∑ i ∈ range (n+1), complexCoeff G i*pullbackMonomial L i n z
  let Q : ℂ → ℂ := fun z => R (z*L z)*(L z+z*deriv L z)
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ (fun i _ =>
    analyticAt_const.mul (pullbackMonomial_analytic L hL h0 i n))
  have hQ : AnalyticAt ℂ Q 0 :=
    (hR.comp_of_eq hm (by simp)).mul (hL.add (analyticAt_id.mul hL.deriv))
  have he : normalizedPullback G L n =ᶠ[𝓝 (0:ℂ)] (fun z => P z+z^(n+1)*Q z) := by
    filter_upwards [ht.eventually hRe,hL.continuousAt.eventually_ne h0] with z hz hzne
    dsimp only [normalizedPullback,P,Q]
    rw [hz]
    simp only [smul_eq_mul,add_mul,add_div]
    congr 1
    · rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [complexCoeff,pullbackMonomial]
      have hin : i ≤ n+1 := by have := mem_range.mp hi; omega
      have hpow : L z^(n+1) = L z^i*L z^(n+1-i) := by
        rw [← pow_add,Nat.add_sub_of_le hin]
      rw [hpow,mul_pow]
      field_simp [hzne,Nat.factorial_ne_zero] <;> ring
    · rw [mul_pow]
      field_simp [hzne] <;> ring
  have hc : complexCoeff (normalizedPullback G L n) n = complexCoeff (fun z => P z+z^(n+1)*Q z) n := by
    unfold complexCoeff
    rw [he.iteratedDeriv_eq]
  rw [hc,LayerProofs.complexCoeff_add P (fun z => z^(n+1)*Q z) hP
    ((analyticAt_id.pow (n+1)).mul hQ),complexCoeff_pow_mul_lt Q hQ (n+1) n (by omega),add_zero]
  change complexCoeff (fun z => ∑ i ∈ range (n+1), complexCoeff G i*pullbackMonomial L i n z) n = _
  have hF (i : ℕ) (_ : i ∈ range (n+1)) :
      AnalyticAt ℂ (fun z => complexCoeff G i*pullbackMonomial L i n z) 0 :=
    analyticAt_const.mul (pullbackMonomial_analytic L hL h0 i n)
  rw [complexCoeff_finsetSum (range (n+1))
    (fun i z => complexCoeff G i*pullbackMonomial L i n z) hF]
  simp_rw [LayerProofs.complexCoeff_const_mul]
  rw [Finset.sum_eq_single n]
  · rw [pullbackMonomial_top L hL h0 n,mul_one]
  · intro i hi hin
    rw [pullbackMonomial_lower L hL h0 i n (by have := mem_range.mp hi; omega),mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

lemma analytic_simple_factor (C : ℂ → ℂ) (hC : AnalyticAt ℂ C 0)
    (h0 : C 0 = 0) (hd : deriv C 0 = 1) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ L 0 = 1 ∧
      C =ᶠ[𝓝 (0:ℂ)] (fun z => z*L z) := by
  have ho : 1 ≤ analyticOrderAt C 0 :=
    Order.one_le_iff_ne_zero.mpr (hC.analyticOrderAt_ne_zero.mpr h0)
  obtain ⟨L,hL,hLe⟩ := (natCast_le_analyticOrderAt hC).mp ho
  have he : C =ᶠ[𝓝 (0:ℂ)] (fun z => z*L z) := by
    filter_upwards [hLe] with z hz
    simpa only [sub_zero,pow_one,smul_eq_mul] using hz
  have hD : HasDerivAt (fun z : ℂ => z*L z) (L 0) 0 := by
    simpa only [Pi.mul_apply,id_eq,one_mul,zero_mul,add_zero] using!
      (hasDerivAt_id (0:ℂ)).mul hL.differentiableAt.hasDerivAt
  have hl0 : L 0 = 1 := by
    have hh := (hD.congr_of_eventuallyEq he).deriv
    rw [hd] at hh
    exact hh.symm
  exact ⟨L,hL,hl0,he⟩

lemma inverse_coefficient_substitution (h J C : ℂ → ℂ)
    (hh : AnalyticAt ℂ h 0) (hJ : AnalyticAt ℂ J 0) (hJ0 : J 0 = 1)
    (hC : AnalyticAt ℂ C 0) (hC0 : C 0 = 0) (hd : deriv C 0 = 1)
    (hroot : ∀ᶠ z in 𝓝 (0:ℂ), z = C z*J (C z)) (n : ℕ) :
    complexCoeff (fun z => h (C z)*deriv C z) n =
      complexCoeff (fun z => h z/J z^(n+1)) n := by
  -- Proposition 8.2 Step 1: x=C J(C), C_x dx=dC. The finite Laurent
  -- calculation above makes the simple-zero contour substitution explicit.
  obtain ⟨L,hL,hL0,hLe⟩ := analytic_simple_factor C hC hC0 hd
  let G : ℂ → ℂ := fun z => h z/J z^(n+1)
  have hG : AnalyticAt ℂ G 0 := hh.div (hJ.pow _) (by simp [hJ0])
  have hLn : L 0 ≠ 0 := by rw [hL0]; exact one_ne_zero
  have he : (fun z => h (C z)*deriv C z) =ᶠ[𝓝 (0:ℂ)] normalizedPullback G L n := by
    filter_upwards [hLe,hLe.eventually_nhds,hroot,hL.eventually_analyticAt,
      hL.continuousAt.eventually_ne hLn] with z hz hze hr hLa hLnz
    have hD : deriv C z = L z+z*deriv L z := by
      have hh := (hasDerivAt_id z).mul hLa.differentiableAt.hasDerivAt
      have hh' : HasDerivAt (fun z : ℂ => z*L z) (L z+z*deriv L z) z := by
        simpa only [Pi.mul_apply,id_eq,one_mul] using! hh
      exact (hh'.congr_of_eventuallyEq hze).deriv
    have hInv : J (z*L z)*L z = 1 := by
      by_cases hz0 : z = 0
      · subst z
        simp [hL0,hJ0]
      · rw [hz] at hr
        apply mul_left_cancel₀ hz0
        calc
          z*(J (z*L z)*L z) = (z*L z)*J (z*L z) := by ring
          _ = z := hr.symm
          _ = z*1 := by ring
    have hJi : J (z*L z) = 1/L z := (eq_div_iff hLnz).mpr hInv
    dsimp only [normalizedPullback,G]
    rw [hz,hD,hJi,div_pow,one_pow]
    field_simp [hLnz] <;> ring
  calc
    complexCoeff (fun z => h (C z)*deriv C z) n = complexCoeff (normalizedPullback G L n) n := by
      unfold complexCoeff
      rw [he.iteratedDeriv_eq]
    _ = complexCoeff G n := normalizedPullback_coefficient G L hG hL hLn n

lemma complexCoeff_power_mul (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (m n : ℕ) (hmn : m ≤ n) :
    complexCoeff (fun z => z^m*H z) n = complexCoeff H (n-m) := by
  have hP : AnalyticAt ℂ (fun z : ℂ => z^m) 0 := analyticAt_id.pow m
  have hder : iteratedDeriv n (fun z => z^m*H z) 0 =
      (n.choose m:ℂ)*(m.factorial:ℂ)*iteratedDeriv (n-m) H 0 := by
    rw [iteratedDeriv_fun_mul (hP.contDiffAt (n := n)) (hH.contDiffAt (n := n))]
    rw [Finset.sum_eq_single m]
    · simp only [iteratedDeriv_fun_pow_zero,ite_true]
    · intro i hi him
      simp only [iteratedDeriv_fun_pow_zero,ite_eq_right him,Nat.cast_zero,mul_zero,zero_mul]
    · intro hh
      exact (hh (Finset.mem_range.mpr (by omega))).elim
  have hfac : (n.choose m:ℂ)*(m.factorial:ℂ)*((n-m).factorial:ℂ) = (n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  unfold complexCoeff
  rw [hder]
  apply (div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)
    (by exact_mod_cast Nat.factorial_ne_zero (n-m))).mpr
  calc
    _ = ((n.choose m:ℂ)*(m.factorial:ℂ)*((n-m).factorial:ℂ))*iteratedDeriv (n-m) H 0 := by ring
    _ = _ := by rw [hfac]; ring

end HarperSquare.Preprint

