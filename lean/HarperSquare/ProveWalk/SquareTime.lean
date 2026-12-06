import HarperSquare.ProveWalk.HamiltonianTime

/-! The regular one-site level charts in Proposition 6.5, Step 1.
On 0<|x|<1 the free-square level has nonzero differential, so its
Hamiltonian dual time form exists at every nonzero coordinate pair. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def squareLevel (p : TimePair) : ℂ := hop p.1*hop p.2/4
def squareDifferential (p : TimePair) : TimePair →ₗ[ℂ] ℂ :=
  (fderiv ℂ squareLevel p).toLinearMap

lemma squareLevel_analytic (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    AnalyticAt ℂ squareLevel p := by
  exact ((analyticAt_fst.add (analyticAt_fst.inv hp.1)).mul
    (analyticAt_snd.add (analyticAt_snd.inv hp.2))).div analyticAt_const (by norm_num)

lemma hop_hasDerivAt (a : ℂ) (ha : a ≠ 0) :
    HasDerivAt hop (1-(a^2)⁻¹) a := by
  simpa only [hop,sub_eq_add_neg] using! (hasDerivAt_id a).add (hasDerivAt_inv ha)

lemma squareDifferential_fst (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    squareDifferential p (1,0) = (1-(p.1^2)⁻¹)*hop p.2/4 := by
  have ha := (squareLevel_analytic p hp).differentiableAt
  have hc := ha.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  simp only [Function.comp_def,id_eq] at hc
  have hd : HasDerivAt (fun a => squareLevel (a,p.2)) ((1-(p.1^2)⁻¹)*hop p.2/4) p.1 := by
    simpa only [squareLevel] using! ((hop_hasDerivAt p.1 hp.1).mul_const (hop p.2)).div_const 4
  exact hc.unique hd

lemma squareDifferential_snd (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    squareDifferential p (0,1) = hop p.1*(1-(p.2^2)⁻¹)/4 := by
  have ha := (squareLevel_analytic p hp).differentiableAt
  have hc := ha.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simp only [Function.comp_def,id_eq] at hc
  have hd : HasDerivAt (fun b => squareLevel (p.1,b)) (hop p.1*(1-(p.2^2)⁻¹)/4) p.2 := by
    simpa only [squareLevel] using! ((hop_hasDerivAt p.2 hp.2).const_mul (hop p.1)).div_const 4
  exact hc.unique hd

lemma squareDifferential_ne_zero (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (hlevel : squareLevel p = (x:ℂ)) :
    squareDifferential p ≠ 0 := by
  have hx0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hx.1)
  have hprod : hop p.1*hop p.2 ≠ 0 := by
    intro hz
    have hh := hlevel
    rw [squareLevel,hz,zero_div] at hh
    exact hx0 hh.symm
  have hA := (mul_ne_zero_iff.mp hprod).1
  have hB := (mul_ne_zero_iff.mp hprod).2
  intro hzero
  have h1 := congrArg (fun L : TimePair →ₗ[ℂ] ℂ => L (1,0)) hzero
  have h2 := congrArg (fun L : TimePair →ₗ[ℂ] ℂ => L (0,1)) hzero
  rw [squareDifferential_fst p hp] at h1
  rw [squareDifferential_snd p hp] at h2
  change (1-(p.1^2)⁻¹)*hop p.2/4 = 0 at h1
  change hop p.1*(1-(p.2^2)⁻¹)/4 = 0 at h2
  have hA2 : p.1^2 = 1 := by
    have he : (p.1^2-1)*hop p.2 = 0 := by
      linear_combination (norm := (field_simp [hp.1] <;> ring)) (4*p.1^2)*h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hB)
  have hB2 : p.2^2 = 1 := by
    have he : (p.2^2-1)*hop p.1 = 0 := by
      linear_combination (norm := (field_simp [hp.2] <;> ring)) (4*p.2^2)*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hA)
  have ha := sq_eq_sq_iff_eq_or_eq_neg.mp (show p.1^2 = (1:ℂ)^2 by simpa using hA2)
  have hb := sq_eq_sq_iff_eq_or_eq_neg.mp (show p.2^2 = (1:ℂ)^2 by simpa using hB2)
  rcases ha with ha|ha <;> rcases hb with hb|hb
  all_goals
    have hre := congrArg Complex.re hlevel
    norm_num [squareLevel,hop,ha,hb] at hre
    obtain ⟨hxlo,hxhi⟩ := abs_lt.mp hx.2
    linarith

lemma square_dual_time (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (hlevel : squareLevel p = (x:ℂ)) :
    ∃ τ : TimePair →ₗ[ℂ] ℂ,
      τ (hamiltonianVelocity 1 p (squareDifferential p)) = 1 ∧
      ∀ v w, wedgeTime (squareDifferential p) τ v w = Complex.I*logTwoForm p v w := by
  obtain ⟨τ,hτ,ht⟩ := hamiltonian_dual_time 1 (by norm_num) p hp (squareDifferential p)
    (squareDifferential_ne_zero p hp x hx hlevel)
  exact ⟨τ,hτ,by simpa only [mul_one] using ht⟩

end HarperSquare.ProveWalk
