import HarperSquare.EnergyCell

noncomputable section
open scoped LaurentPolynomial ComplexConjugate
open Matrix Polynomial
namespace HarperSquare

theorem energyMatrixAction_diagonal (f : Flux) (d : Fin f.q → EnergyLaurent)
    (v : Fin f.q → Amplitudes) (i : Fin f.q) :
    energyMatrixAction f (Matrix.diagonal d) v i=energyFormalAction (d i) (v i) := by
  simp [energyMatrixAction_apply,diagonal_apply,apply_ite,ite_apply]

theorem energyMatrixAction_U (f : Flux) (z : EnergyLaurent)
    (v : Fin f.q → Amplitudes) (i : Fin f.q) :
    energyMatrixAction f (energyFormalU f z) v i =
      energyFormalAction (if i.val+1=f.q then z else 1)
        (v ⟨(i.val+1)%f.q,Nat.mod_lt _ f.q_pos⟩) := by
  classical
  rw [energyMatrixAction_apply]
  let j : Fin f.q := ⟨(i.val+1)%f.q,Nat.mod_lt _ f.q_pos⟩
  rw [Finset.sum_eq_single j]
  · simp [energyFormalU,j]
  · intro k hk hkj
    have hne : k.val ≠ (i.val+1)%f.q := by intro h; exact hkj (Fin.ext h)
    simp [energyFormalU,hne]
  · simp

theorem energyMatrixAction_Uback (f : Flux) (z : EnergyLaurent)
    (v : Fin f.q → Amplitudes) (i : Fin f.q) :
    energyMatrixAction f (energyFormalU f z).transpose v i =
      if h : 0 < i.val then v ⟨i.val-1,by omega⟩ else
        energyFormalAction z (v ⟨f.q-1,by have := f.q_pos; omega⟩) := by
  classical
  rw [energyMatrixAction_apply]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi]
    let j : Fin f.q := ⟨i.val-1,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hs : j.val+1=i.val := by dsimp [j]; omega
      have hq : j.val+1<f.q := by omega
      simp [energyFormalU,transpose_apply,hs,Nat.mod_eq_of_lt i.isLt,ne_of_lt i.isLt,j]
    · intro k hk hkj
      by_cases hwrap : k.val+1=f.q
      · simp [energyFormalU,transpose_apply,hwrap,hi.ne']
      · have hkq : k.val+1<f.q := by omega
        have hne : i.val≠k.val+1 := by intro h; apply hkj; apply Fin.ext; dsimp [j]; omega
        simp [energyFormalU,transpose_apply,Nat.mod_eq_of_lt hkq,hne]
    · simp
  · rw [dite_eq_right hi]
    have hi0 : i.val=0 := by omega
    let j : Fin f.q := ⟨f.q-1,by have := f.q_pos; omega⟩
    have hjq : j.val+1=f.q := by dsimp [j]; have := f.q_pos; omega
    rw [Finset.sum_eq_single j]
    · simp [energyFormalU,transpose_apply,hjq,hi0,j]
    · intro k hk hkj
      have hkq : k.val+1<f.q := by
        have hkne : k.val≠f.q-1 := by intro h; exact hkj (Fin.ext h)
        omega
      simp [energyFormalU,transpose_apply,Nat.mod_eq_of_lt hkq,hi0]
    · simp

theorem energyCell_forward (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (energyFormalU f energyEastWrap) (energyCellEncode f v)=
      energyCellEncode f (east v) := by
  funext i s
  rw [energyMatrixAction_U]
  by_cases hwrap : i.val+1=f.q
  · simp only [hwrap,ite_true,Nat.mod_self,energyFormalAction_east]
    change v ((f.q:ℤ)*(s.1+1)+0,s.2)=v ((f.q:ℤ)*s.1+i.val+1,s.2)
    congr 1
    congr 1
    have hc : (f.q:ℤ)=(i.val:ℤ)+1 := by exact_mod_cast hwrap.symm
    rw [hc]
    ring
  · have hlt : i.val+1<f.q := by omega
    simp only [hwrap,ite_false,map_one,Module.End.one_apply,Nat.mod_eq_of_lt hlt]
    change v ((f.q:ℤ)*s.1+(i.val+1:ℕ),s.2)=v ((f.q:ℤ)*s.1+i.val+1,s.2)
    congr 1
    push_cast
    ring

theorem energyCell_backward (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (energyFormalU f energyWestWrap).transpose (energyCellEncode f v)=
      energyCellEncode f (west v) := by
  funext i s
  rw [energyMatrixAction_Uback]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi]
    change v ((f.q:ℤ)*s.1+(i.val-1:ℕ),s.2)=v ((f.q:ℤ)*s.1+i.val-1,s.2)
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
    ring
  · rw [dite_eq_right hi,energyFormalAction_west]
    have hi0 : i.val=0 := by omega
    change v ((f.q:ℤ)*(s.1+(-1))+(f.q-1:ℕ),s.2)=v ((f.q:ℤ)*s.1+i.val-1,s.2)
    congr 1
    rw [hi0]
    rw [Nat.cast_sub f.q_pos,Nat.cast_one]
    ring

theorem omega_cell (f : Flux) (n : ℤ) (i : Fin f.q) :
    omega f^((f.q:ℤ)*n+i.val)=omega f^i.val := by
  rw [zpow_add₀ (omega_ne_zero f),_root_.zpow_mul,zpow_natCast,
    (omega_primitive f).pow_eq_one,_root_.one_zpow,one_mul,zpow_natCast]

theorem energyCell_north (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (Matrix.diagonal fun j =>
      algebraMap ℂ EnergyLaurent (omega f^j.val)*energyNorthStep) (energyCellEncode f v)=
        energyCellEncode f (north f v) := by
  funext i s
  rw [energyMatrixAction_diagonal,map_mul,AlgHom.commutes,energyFormalAction_north]
  change omega f^i.val*v ((f.q:ℤ)*s.1+i.val,s.2+1)=
    omega f^((f.q:ℤ)*s.1+i.val)*v ((f.q:ℤ)*s.1+i.val,s.2+1)
  rw [omega_cell]

theorem energyCell_south (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (Matrix.diagonal fun j =>
      algebraMap ℂ EnergyLaurent (conj (omega f^j.val))*energySouthStep) (energyCellEncode f v)=
        energyCellEncode f (south f v) := by
  funext i s
  rw [energyMatrixAction_diagonal,map_mul,AlgHom.commutes,energyFormalAction_south]
  have hc : conj (omega f^i.val)=(omega f^i.val)⁻¹ :=
    (Complex.inv_eq_conj (by rw [norm_pow,(omega_primitive f).norm'_eq_one
      (Nat.ne_of_gt f.q_pos),one_pow])).symm
  change conj (omega f^i.val)*v ((f.q:ℤ)*s.1+i.val,s.2+(-1))=
    omega f^(-((f.q:ℤ)*s.1+i.val))*v ((f.q:ℤ)*s.1+i.val,s.2-1)
  rw [_root_.zpow_neg,omega_cell,hc]
  rfl

/-- The formal q-cell matrix acts on encoded amplitudes as the original infinite-lattice operator. -/
theorem energyCell_intertwines (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (energyFormalHarper f) (energyCellEncode f v)=
      energyCellEncode f (squareHarper f v) := by
  simp only [energyFormalHarper,map_add,LinearMap.add_apply,
    energyCell_forward,energyCell_backward,energyCell_north,energyCell_south]
  simp [squareHarper,map_add]

theorem energyCell_pow (f : Flux) (n : ℕ) (v : Amplitudes) :
    energyCellEncode f (((squareHarper f)^n) v)=
      ((energyMatrixAction f (energyFormalHarper f))^n) (energyCellEncode f v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ,Module.End.mul_apply,ih,← energyCell_intertwines]

theorem energyCell_aeval (f : Flux) (p : ℝ[X]) (v : Amplitudes) :
    energyCellEncode f (Polynomial.aeval (squareHarper f) p v)=
      Polynomial.aeval (energyMatrixAction f (energyFormalHarper f)) p (energyCellEncode f v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial,Module.End.mul_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply,
      LinearMap.map_smul_of_tower,energyCell_pow]

theorem energyCellShift_pow (m : ℤ) (n : ℕ) :
    (energyCellShift m)^n=energyCellShift ((n:ℤ)*m) := by
  induction n with
  | zero => ext v s; simp [energyCellShift]
  | succ n ih =>
    rw [pow_succ,ih]
    ext v s
    change v ((s.1+(n:ℤ)*m)+m,s.2)=v (s.1+((n+1:ℕ):ℤ)*m,s.2)
    congr 1
    push_cast
    ring

theorem energyRowShift_pow (m : ℤ) (n : ℕ) :
    (energyRowShift m)^n=energyRowShift ((n:ℤ)*m) := by
  induction n with
  | zero => ext v s; simp [energyRowShift]
  | succ n ih =>
    rw [pow_succ,ih]
    ext v s
    change v (s.1,(s.2+(n:ℤ)*m)+m)=v (s.1,s.2+((n+1:ℕ):ℤ)*m)
    congr 1
    push_cast
    ring

theorem energy_north_pow (f : Flux) (n : ℕ) (v : Amplitudes) (s : ℤ × ℤ) :
    ((north f)^n) v s=omega f^(s.1*(n:ℤ))*v (s.1,s.2+n) := by
  induction n generalizing v s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change omega f^s.1*(((north f)^n) v (s.1,s.2+1))=_
    rw [ih,← mul_assoc,← zpow_add₀ (omega_ne_zero f)]
    congr 2 <;> push_cast <;> ring

theorem energy_south_pow (f : Flux) (n : ℕ) (v : Amplitudes) (s : ℤ × ℤ) :
    ((south f)^n) v s=omega f^((-s.1)*(n:ℤ))*v (s.1,s.2-n) := by
  induction n generalizing v s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change omega f^(-s.1)*(((south f)^n) v (s.1,s.2-1))=_
    rw [ih,← mul_assoc,← zpow_add₀ (omega_ne_zero f)]
    congr 2 <;> push_cast <;> ring

theorem energy_north_period (f : Flux) : (north f)^f.q=energyRowShift f.q := by
  ext v s
  rw [energy_north_pow]
  have he : omega f^(s.1*(f.q:ℤ))=1 := by
    rw [mul_comm,_root_.zpow_mul,zpow_natCast,(omega_primitive f).pow_eq_one,_root_.one_zpow]
  rw [he,one_mul]
  rfl

theorem energy_south_period (f : Flux) : (south f)^f.q=energyRowShift (-(f.q:ℤ)) := by
  ext v s
  rw [energy_south_pow]
  have he : omega f^((-s.1)*(f.q:ℤ))=1 := by
    rw [mul_comm,_root_.zpow_mul,zpow_natCast,(omega_primitive f).pow_eq_one,_root_.one_zpow]
  rw [he,one_mul]
  rfl

/-- The four formal wraps act as the four physical whole-period lattice hops. -/
theorem energyCell_wraps (f : Flux) (v : Amplitudes) :
    energyMatrixAction f (Matrix.scalar (Fin f.q) (energyFormalWrap f)) (energyCellEncode f v)=
      energyCellEncode f ((east^f.q+west^f.q+(north f)^f.q+(south f)^f.q) v) := by
  have he : east=energyCellShift 1 := rfl
  have hw : west=energyCellShift (-1) := by ext u s; rfl
  funext i s
  rw [Matrix.scalar_apply,energyMatrixAction_diagonal]
  simp only [energyFormalWrap,map_add,map_pow,energyFormalAction_east,energyFormalAction_west,
    energyFormalAction_north,energyFormalAction_south,energyRowShift_pow,
    LinearMap.add_apply,he,hw,energyCellShift_pow,energy_north_period,energy_south_period]
  change v ((f.q:ℤ)*(s.1+1)+i.val,s.2)+v ((f.q:ℤ)*(s.1+(-1))+i.val,s.2)+
    v ((f.q:ℤ)*s.1+i.val,s.2+(f.q:ℤ)*1)+v ((f.q:ℤ)*s.1+i.val,s.2+(f.q:ℤ)*(-1))=
      v (((f.q:ℤ)*s.1+i.val)+(f.q:ℤ)*1,s.2)+v (((f.q:ℤ)*s.1+i.val)+(f.q:ℤ)*(-1),s.2)+
        v ((f.q:ℤ)*s.1+i.val,s.2+f.q)+v ((f.q:ℤ)*s.1+i.val,s.2+(-(f.q:ℤ)))
  congr 2 <;> ring

theorem energy_operator_chambers (f : Flux) :
    Polynomial.aeval (squareHarper f) (P f)=
      east^f.q+west^f.q+(north f)^f.q+(south f)^f.q := by
  have h := congrArg (energyMatrixAction f) (energyFormal_cayley_hamilton f)
  have he := Polynomial.aeval_algHom_apply ((energyMatrixAction f).restrictScalars ℝ)
    (energyFormalHarper f) (P f)
  change Polynomial.aeval (energyMatrixAction f (energyFormalHarper f)) (P f)=
    energyMatrixAction f (Polynomial.aeval (energyFormalHarper f) (P f)) at he
  rw [← he] at h
  apply LinearMap.ext
  intro v
  apply energyCellEncode_injective f
  rw [energyCell_aeval,h,energyCell_wraps]

end HarperSquare


