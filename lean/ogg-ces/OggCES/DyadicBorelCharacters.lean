import OggCES.DyadicProjectiveCharacters
import OggCES.DyadicLocalShears

/-! # The lower Borel contributes only the diagonal character modulo r -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups

abbrev localBorel {r e : ℕ} [Fact r.Prime] (he : 0<e) := (lowerBorel r).comap (slResidue (p:=r) he)

private theorem borel_det {r : ℕ} [Fact r.Prime] (g : SL(2,ZMod r)) (hb : g 0 1=0) :
    g 0 0*g 1 1=1 := by
  have d := (det_fin_two g.val).symm.trans g.property
  simpa only [hb,zero_mul,sub_zero] using d

def borelDiagonal {r e : ℕ} [Fact r.Prime] (he : 0<e) : localBorel (r:=r) he →* (ZMod r)ˣ where
  toFun g := Units.mk0 (slResidue he g.val 1 1) (by
    have det := borel_det (slResidue he g.val) g.property
    intro h
    rw [h,mul_zero] at det
    exact zero_ne_one det)
  map_one' := by
    apply Units.ext
    change slResidue he 1 1 1=1
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Units.ext
    change slResidue he (g.val*h.val) 1 1=slResidue he g.val 1 1*slResidue he h.val 1 1
    rw [map_mul]
    have z : slResidue he h.val 0 1=0 := h.property
    change ((slResidue he g.val).val*(slResidue he h.val).val) 1 1=_
    simp [Matrix.mul_apply,Fin.sum_univ_two,z]

theorem borelDiagonal_surjective {r e : ℕ} [Fact r.Prime] (he : 0<e) :
    Function.Surjective (borelDiagonal (r:=r) he) := by
  intro u
  let D : SL(2,ZMod r) := ⟨!![(↑u⁻¹:ZMod r),0;0,(u:ZMod r)],by rw [det_fin_two_of,zero_mul,sub_zero,Units.inv_mul]⟩
  obtain ⟨g,hg⟩ := slResidue_surjective he D
  have mem : g∈localBorel (r:=r) he := by change slResidue he g 0 1=0; rw [hg]; rfl
  refine ⟨⟨g,mem⟩,Units.ext ?_⟩
  change slResidue he g 1 1=(u:ZMod r)
  rw [hg]
  rfl

private theorem lower_product {R : Type*} [CommRing R] (u v : R) :
    lowerShear u*lowerShear v=lowerShear (u+v) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((lowerShear u).val*(lowerShear v).val) i j=_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,lowerShear]

private theorem lower_exponent {r : ℕ} [Fact r.Prime] (t : ZMod r) : lowerShear t^r=1 := by
  have hp (k : ℕ) : lowerShear t^k=lowerShear (k • t) := by
    induction k with
    | zero => rw [pow_zero,zero_smul]; apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [lowerShear]
    | succ k ih => rw [pow_succ,ih,lower_product,succ_nsmul]
  rw [hp,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

/-- Every dyadic character of the full inverse image of the lower Borel
factors through its bottom-right entry modulo r. -/
theorem local_borel_character {r e : ℕ} [hp : Fact r.Prime] (he : 0<e) (odd : Odd r)
    (χ : localBorel (r:=r) he →* Mu) : ∃ φ : (ZMod r)ˣ →* Mu, φ.comp (borelDiagonal he)=χ := by
  let f := borelDiagonal (r:=r) he
  have kernel : f.ker≤χ.ker := by
    intro g hg
    let s := slResidue he g.val
    have dd : s 1 1=1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    have z : s 0 1=0 := g.property
    have aa : s 0 0=1 := by simpa only [dd,mul_one] using borel_det s z
    have eqn : s=lowerShear (s 1 0) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [lowerShear,dd,z,aa]
    let t := slResidue (p:=r) he
    have mem : g.val^r∈t.ker := by
      change slResidue he (g.val^r)=1
      rw [map_pow,show slResidue he g.val=s from rfl,eqn,lower_exponent]
    let u : t.ker := ⟨g.val^r,mem⟩
    let _ : NeZero (r^e) := ⟨(pow_pos hp.out.pos _).ne'⟩
    have eqv : g^(r*Nat.card t.ker)=1 := Subtype.ext (by
      change g.val^(r*Nat.card t.ker)=1
      rw [pow_mul]
      exact congrArg Subtype.val (pow_card_eq_one' (x:=u)))
    have power : χ g^(r*Nat.card t.ker)=1 := by rw [← map_pow,eqv,map_one]
    apply (mu_is_two_group.powEquiv ((odd.mul (slResidue_odd_kernel (p:=r) he odd)).coprime_two_left)).injective
    simpa only [IsPGroup.powEquiv_apply,one_pow] using power
  let onto := borelDiagonal_surjective (r:=r) he
  exact ⟨_,f.liftOfRightInverse_comp (Function.surjInv onto) (Function.surjInv_eq onto) ⟨χ,kernel⟩⟩

end OggCES.J0.DyadicCohomology

