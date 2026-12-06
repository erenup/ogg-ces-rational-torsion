import OggCES.CubicCongruenceElimination
import OggCES.CubicDiagonalWitness

/-! # Congruence characters of Γ₀(N) trivial on the upper and lower unipotents -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- The lower diagonal entry as a unit modulo N. -/
def diagonalUnit (N : ℕ) : Gamma0 N →* (ZMod N)ˣ := (Gamma0Map N).toHomUnits

theorem diagonalUnit_surjective {N : ℕ} (np : 0<N) : Function.Surjective (diagonalUnit N) := by
  intro d
  obtain ⟨g,_,_,_,hd⟩ := CubicDescent.lift_diagonal_residue np one_pos np d
  exact ⟨⟨g.val,g.property.1⟩,Units.ext hd⟩

private abbrev upper (N : ℕ) (t : ℤ) := translation N ^ t
private abbrev lower (N : ℕ) (t : ℤ) := lowerUnipotent N (Multiplicative.ofAdd t)

private theorem upper_entries (N : ℕ) (t : ℤ) : (upper N t).val.val = !![1,t;0,1] := coe_T_zpow t

private theorem lower_entries (N : ℕ) (t : ℤ) : (lower N t).val.val = !![1,0;(N:ℤ)*t,1] := rfl

private theorem lower_power (N : ℕ) (t : ℤ) : lower N t = (lowerGenerator N)^t := by
  rw [lowerGenerator,← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

private theorem lower_div {N : ℕ} (g : Gamma0 N) : (N:ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)

private theorem shear {N : ℕ} (g : Gamma0 N) (l r : ℤ) :
    let z := lower N l * g * upper N r
    z.val 0 0 = g.val 0 0 ∧ z.val 0 1 = g.val 0 1 + g.val 0 0*r ∧
    z.val 1 0 = g.val 1 0 + (N:ℤ)*l*g.val 0 0 := by
  change ((!![1,0;(N:ℤ)*l,1]*g.val.val)*(T^r).val) 0 0 = _ ∧
    ((!![1,0;(N:ℤ)*l,1]*g.val.val)*(T^r).val) 0 1 = _ ∧
    ((!![1,0;(N:ℤ)*l,1]*g.val.val)*(T^r).val) 1 0 = _
  rw [coe_T_zpow]
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,add_comm]

private theorem character_at_pivot {C : Type*} [Group C] {N m : ℕ} {χ : Gamma0 N →* C}
    (period : CongruenceAt m χ) (hu : ∀ t, χ (upper N t)=1) (hl : ∀ t, χ (lower N t)=1)
    (g h : Gamma0 N) (same : g.val 0 0 = h.val 0 0) (v : ℤ) (inv : (g.val 0 0 : ZMod m)*v=1) :
    χ g = χ h := by
  obtain ⟨c,gc⟩ := lower_div g
  obtain ⟨d,hc⟩ := lower_div h
  let l := (d-c)*v
  let r := (h.val 0 1-g.val 0 1)*v
  let z := lower N l * g * upper N r
  obtain ⟨za,zb,zc⟩ := shear g l r
  have aa : (z.val 0 0 : ZMod m) = h.val 0 0 := congrArg (Int.cast (R:=ZMod m)) (za.trans same)
  have bb : (z.val 0 1 : ZMod m) = h.val 0 1 := by
    rw [show z.val 0 1 = _ from zb]
    dsimp only [r]
    push_cast
    linear_combination ((h.val 0 1 : ZMod m)-g.val 0 1)*inv
  have cc : (z.val 1 0 : ZMod m) = h.val 1 0 := by
    rw [show z.val 1 0 = _ from zc,gc,hc]
    dsimp only [l]
    push_cast
    linear_combination (N:ZMod m)*((d:ZMod m)-c)*inv
  have det (k : Gamma0 N) : (k.val 0 0 : ZMod m)*k.val 1 1 - k.val 0 1*k.val 1 0 = 1 := by
    simpa using congrArg (Int.castRingHom (ZMod m)) ((det_fin_two k.val.val).symm.trans k.val.property)
  have dz := det z
  rw [aa,bb,cc] at dz
  have dd : (z.val 1 1 : ZMod m) = h.val 1 1 := by
    rw [same] at inv
    linear_combination (v:ZMod m)*(dz-det h) - ((z.val 1 1 : ZMod m)-h.val 1 1)*inv
  have eqn := period.eq_of_reduce_eq (g:=z) (h:=h) (by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact aa | exact bb | exact cc | exact dd)
  simpa only [z,map_mul,hu,hl,one_mul,mul_one] using eqn

/-- A character of Γ₀(N) with any principal period which kills T and the
lower unipotent of width N is a Dirichlet character of the lower right entry. -/
theorem character_of_trivial_parabolics {C : Type*} [Group C] {N m : ℕ} (np : 0<N) (mp : 0<m)
    (χ : Gamma0 N →* C) (period : CongruenceAt m χ) (atT : χ (translation N)=1)
    (atL : χ (lowerGenerator N)=1) : ∃ ψ : (ZMod N)ˣ →* C, ψ.comp (diagonalUnit N)=χ := by
  have hu (t : ℤ) : χ (upper N t) = 1 := by rw [upper,map_zpow,atT,_root_.one_zpow]
  have hl (t : ℤ) : χ (lower N t) = 1 := by rw [lower_power,map_zpow,atL,_root_.one_zpow]
  let f := diagonalUnit N
  have kernel : f.ker ≤ χ.ker := by
    intro g mem
    have gr : g ∈ Gamma1' N := congrArg Units.val (MonoidHom.mem_ker.mp mem)
    have ga := ((Gamma1_to_Gamma0_mem g).mp gr).1
    obtain ⟨k,ak⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 0 0-1) N).mp (by simp [ga])
    obtain ⟨c,gc⟩ := lower_div g
    have cop : IsCoprime (g.val 0 0) (g.val 1 0) := by
      refine ⟨g.val 1 1, -(g.val 0 1), ?_⟩
      linear_combination (det_fin_two g.val.val).symm.trans g.val.property
    obtain ⟨j,unit⟩ := unit_pivot m mp _ _ cop
    let x := upper N j*g
    have xa : x.val 0 0 = g.val 0 0+j*g.val 1 0 := by
      change ((upper N j).val.val*g.val.val) 0 0 = _
      rw [upper_entries]
      simp [Matrix.mul_apply,Fin.sum_univ_two]
    rw [← xa] at unit
    obtain ⟨v,hv⟩ := ZMod.intCast_surjective (↑unit.unit⁻¹ : ZMod m)
    have inv : (x.val 0 0 : ZMod m)*(v:ZMod m)=1 := by rw [hv]; exact unit.unit.val_inv
    let y := upper N (k+j*c)*lower N 1
    have ya : x.val 0 0 = y.val 0 0 := by
      change x.val 0 0 = ((upper N (k+j*c)).val.val*(lower N 1).val.val) 0 0
      rw [upper_entries,lower_entries,xa,gc]
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_one]
      linear_combination ak
    have eqn := character_at_pivot period hu hl x y ya v inv
    simpa only [MonoidHom.mem_ker,x,y,map_mul,hu,hl,one_mul,mul_one] using eqn
  let onto := diagonalUnit_surjective np
  exact ⟨(f.liftOfRightInverse _ (Function.surjInv_eq onto)) ⟨_,kernel⟩,
    f.liftOfRightInverse_comp _ (Function.surjInv_eq onto) ⟨_,kernel⟩⟩

end OggCES.J0.DyadicCharacter

