import OggCES.CubicTowerCharacter
import OggCES.PrimePowerTowerGalois

/-! # Finite-order characters of actual rational-coefficient tower elements -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function CongruenceFourier CubicCharacter CongruenceSubgroup RationalTranslation
open scoped MatrixGroups

private theorem scalar_from_power {n : ℕ} (hn : 0<n) {x y : tower} (nx : x≠0) (same : y^n=x^n) :
    ∃ u : ℂˣ, (u:ℂ)^n=1 ∧ y.val=HahnSeries.C (u:ℂ)*x.val := by
  have hx : x.val ≠ 0 := fun h ↦ nx (Subtype.ext h)
  have eqn : y.val^n=x.val^n := congrArg Subtype.val same
  have root : (y.val/x.val)^n=1 := by rw [div_pow,eqn,div_self (pow_ne_zero _ hx)]
  let : NeZero n := ⟨hn.ne'⟩
  have prim := phase_primitive hn
  have p := prim.map_of_injective (f:=(HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  obtain ⟨i,_,hi⟩ := p.eq_pow_of_pow_eq_one root
  have unit : (phase n ^ i)^n = 1 := by rw [pow_right_comm,prim.pow_eq_one,one_pow]
  refine ⟨Units.mk0 _ (pow_ne_zero i (prim.ne_zero hn.ne')),unit,?_⟩
  change y.val = HahnSeries.C (phase n ^ i)*x.val
  rw [map_pow,hi,div_mul_cancel₀ _ hx]

private theorem slash_scalar {n : ℕ} (hn : 0<n) {c : ℂ} (hc : c^n=1) {x y : tower}
    (h : y.val=HahnSeries.C c*x.val) (g : SL(2,ℤ)) :
    (modularSlash g y).val=HahnSeries.C c*(modularSlash g x).val := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,_,e⟩ := (phase_primitive hn).eq_pow_of_pow_eq_one hc
  let a : algebraicConstants := ⟨c,by rw [← e]; exact (algebraicClosure ℚ ℂ).pow_mem (algebraicPhase ⟨n,hn⟩).property i⟩
  let A := (constantGenerator a).value
  have ca : A.val=HahnSeries.C c := constantGenerator_val a
  have eqn : y=A*x := Subtype.ext (by rw [h,← ca]; rfl)
  rw [eqn,map_mul,show modularSlash g A=A from constant_mem_levelOne a g trivial,Subfield.coe_mul,ca]

/-- A power fixed by Γ₀(N) yields a character with values in actual
complex n-th roots of unity. The level of the character comes from the
principal stabilizer of x. Complex conjugation of the coefficients gives
the determinant-minus-one compatibility. -/
theorem character_of_rational_tower_power {N n : ℕ} (hn : 0<n) (x : tower) (nx : x≠0)
    (fixed : x^n ∈ slashFixed (Gamma0 N)) (real : towerConjugation x=x) :
    ∃ (χ : Gamma0 N →* ℂˣ) (m : ℕ+), CongruenceAt m χ ∧ (∀ g, (χ g)^n=1) ∧
      χ.comp (reflectGammaZero N)=χ⁻¹ ∧ χ (negativeId N)=1 ∧
      ∀ g : Gamma0 N, (modularSlash g.val x).val=HahnSeries.C (χ g : ℂ)*x.val := by
  have powers (g : Gamma0 N) : (modularSlash g.val x)^n=x^n := by rw [← map_pow,fixed g.val g.property]
  choose u hu law using fun g : Gamma0 N ↦ scalar_from_power hn nx (powers g)
  have hx : x.val ≠ 0 := fun h ↦ nx (Subtype.ext h)
  have cancel {a b : ℂ} (h : (HahnSeries.C a:PuiseuxAmbient)*x.val=HahnSeries.C b*x.val) : a=b :=
    HahnSeries.C_injective (mul_right_cancel₀ hx h)
  let χ : Gamma0 N →* ℂˣ := {
    toFun := u
    map_one' := by
      apply Units.ext
      apply cancel
      rw [← law,Subgroup.coe_one,modularSlash_one,Units.val_one,map_one,one_mul]
    map_mul' g h := by
      apply Units.ext
      apply cancel
      rw [← law,Subgroup.coe_mul,modularSlash_mul,slash_scalar hn (hu g) (law g) h.val,law,
        Units.val_mul,map_mul,mul_assoc] }
  obtain ⟨m,hm⟩ := exists_principal_fixed x
  refine ⟨χ,m,?_,fun g ↦ Units.ext (hu g),?_,?_,law⟩
  · intro g hg
    apply Units.ext
    apply cancel
    change HahnSeries.C (u g:ℂ)*x.val=HahnSeries.C (1:ℂ)*x.val
    rw [← law,hm g.val hg,map_one,one_mul]
  · ext g : 1
    apply Units.ext
    have eqn := congrArg Subtype.val (modularSlash_reflection g.val x)
    change (modularSlash g.val (towerConjugation x)).val =
      coefficientEquiv complexConjugation (modularSlash (reflectGammaZero N g).val x).val at eqn
    have realVal : coefficientEquiv complexConjugation x.val = x.val := congrArg Subtype.val real
    rw [real,law,law,map_mul,realVal] at eqn
    have cs (d : ℂ) : coefficientEquiv complexConjugation (HahnSeries.C d) = HahnSeries.C (complexConjugation d) :=
      HahnSeries.map_single (Γ:=ℚ) (a:=0) (r:=d) complexConjugation.toRingHom.toZeroHom
    rw [cs] at eqn
    have eqVal := cancel eqn
    have conj (g : Gamma0 N) : complexConjugation (u g:ℂ) = (u g:ℂ)⁻¹ :=
      (RCLike.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (hu g) hn.ne')).symm
    rw [conj] at eqVal
    simp only [MonoidHom.comp_apply,MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    change (u (reflectGammaZero N g):ℂ) = (u g:ℂ)⁻¹
    rw [eqVal,inv_inv]
  · apply Units.ext
    apply cancel
    change HahnSeries.C (u (negativeId N):ℂ)*x.val=HahnSeries.C (1:ℂ)*x.val
    rw [← law,show (negativeId N).val = -1 from rfl,modularSlash_negative_identity,map_one,one_mul]

end OggCES.J0.DyadicCharacter

