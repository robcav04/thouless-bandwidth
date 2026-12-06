import HarperSquare.ProveSite.BlochHops
import HarperSquare.EnergyBloch

/-! Proposition 2.1: the Bloch closing phases run independently over the
unit circle; the finite operators are exactly the magnetic blocks of §2.1. -/
noncomputable section
open scoped ComplexConjugate InnerProductSpace ENNReal
open Matrix MeasureTheory
namespace HarperSquare.ProveSite

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem cellPred_iff (f : Flux) (a b : Fin f.q) :
    a=cellPred f b ↔ b.val=(a.val+1)%f.q := by
  rw [Fin.ext_iff]
  change a.val=(if b.val=0 then f.q-1 else b.val-1) ↔ _
  by_cases ha : a.val+1=f.q
  · rw [ha,Nat.mod_self]
    split_ifs <;> omega
  · have hl : a.val+1<f.q := by omega
    rw [Nat.mod_eq_of_lt hl]
    split_ifs <;> omega

theorem cellPred_seam (f : Flux) (a b : Fin f.q) (h : a=cellPred f b) :
    b.val=0 ↔ a.val+1=f.q := by
  have hh : a.val=(if b.val=0 then f.q-1 else b.val-1) := Fin.ext_iff.mp h
  have := f.q_pos
  split_ifs at hh <;> omega

theorem blochU_block (f : Flux) (x : BlochTorus) (a : ℝ)
    (ha : fourier (-1) (x 0)=phase a) :
    blochU f x=Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (blockU f a) := by
  apply congrArg (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ))
  ext j m
  simp only [Matrix.of_apply]
  by_cases h : j=cellPred f m
  · have hh := (cellPred_iff f j m).mp h
    simp only [blockU,if_pos h,if_pos hh]
    simp only [cellPred_seam f j m h,ha]
  · have hh : ¬m.val=(j.val+1)%f.q := mt (cellPred_iff f j m).mpr h
    simp only [blockU,if_neg h,if_neg hh]

theorem omega_nat_phase (f : Flux) (j : ℕ) :
    omega f^(j:ℤ)=phase (2*Real.pi*frequency f*j) := by
  rw [zpow_natCast]
  simp only [omega,phase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_sum (a b : ℝ) : phase (a+b)=phase a*phase b := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem blochV_block (f : Flux) (x : BlochTorus) (b : ℝ)
    (hb : fourier (-1) (x 1)=phase b) :
    blochV f x=Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (blockV f b) := by
  apply congrArg (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ))
  congr 1
  funext j
  rw [hb,omega_nat_phase,← phase_sum]

theorem blochH_block (f : Flux) (x : BlochTorus) (a b : ℝ)
    (ha : fourier (-1) (x 0)=phase a) (hb : fourier (-1) (x 1)=phase b) :
    blochH f x=Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f a b) := by
  change blochU f x+star (blochU f x)+blochV f x+star (blochV f x)=_
  rw [blochU_block f x a ha,blochV_block f x b hb]
  simp only [Hblock,map_add]
  have hs (A : Block f) :
      Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) A.conjTranspose=
        star (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) A) :=
    map_star (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)) A
  rw [hs,hs]
  abel

theorem fourier_real_phase (a : ℝ) :
    fourier (T := (1:ℝ)) (-1) (a : UnitAddCircle)=phase (-2*Real.pi*a) := by
  rw [fourier_coe_apply,phase]
  congr 1
  push_cast
  ring

theorem phase_fourier_real (a : ℝ) :
    fourier (T := (1:ℝ)) (-1) ((-a/(2*Real.pi) : ℝ) : UnitAddCircle)=phase a := by
  rw [fourier_real_phase]
  congr 1
  field_simp

theorem blochH_all_blocks (f : Flux) :
    Set.range (fun x => blochH f x)=Set.range (fun ab : ℝ×ℝ =>
      Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f ab.1 ab.2)) := by
  ext A
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) (x 0)
    obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) (x 1)
    change (a : UnitAddCircle)=x 0 at ha
    change (b : UnitAddCircle)=x 1 at hb
    refine ⟨(-2*Real.pi*a,-2*Real.pi*b),?_⟩
    exact (blochH_block f x _ _ (ha ▸ fourier_real_phase a) (hb ▸ fourier_real_phase b)).symm
  · rintro ⟨⟨a,b⟩,rfl⟩
    let x : BlochTorus := ![((-a/(2*Real.pi):ℝ) : UnitAddCircle),
      ((-b/(2*Real.pi):ℝ) : UnitAddCircle)]
    exact ⟨x,blochH_block f x a b (phase_fourier_real a) (phase_fourier_real b)⟩

end HarperSquare.ProveSite

