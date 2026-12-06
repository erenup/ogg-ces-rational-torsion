import OggCES.DyadicFiniteCentralProduct
import OggCES.DyadicLocalShears
import OggCES.GammaZeroDescent

/-! # Integral reduction onto the finite groups in dyadic descent

Both elementary transvections at the prime-power factor lift to integral
matrices congruent to the identity at the complementary level. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

def pairReduction (r e M m : ℕ) : Gamma0 M →* productGroup r e M m :=
  (reduceOn M (r^e)).prod (reduceOn M m).rangeRestrict

def levelProjection (r e M m : ℕ) : Gamma0 M →* projectiveProduct r e M m :=
  (projectivize r e M m).comp (pairReduction r e M m)

private theorem lift_coefficient {r e m : ℕ} (cop : r.Coprime m) (t : ZMod (r^e)) :
    ∃ w : ℤ, (m:ℤ)∣w ∧ (w:ZMod (r^e))=t := by
  let u := ZMod.unitOfCoprime m (cop.symm.pow_right e)
  obtain ⟨k,h⟩ := ZMod.intCast_surjective ((↑u⁻¹:ZMod (r^e))*t)
  refine ⟨(m:ℤ)*k,⟨k,rfl⟩,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,h]
  change (u:ZMod (r^e))*((↑u⁻¹:ZMod (r^e))*t)=t
  rw [← mul_assoc,Units.mul_inv,one_mul]

private theorem cast_upper (n : ℕ) (w : ℤ) :
    SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (upperShear w)=upperShear (w:ZMod n) := by
  ext i j
  change (((!![1,w;0,1]) i j):ZMod n)=_
  fin_cases i <;> fin_cases j <;> simp [upperShear]

private theorem cast_lower (n : ℕ) (w : ℤ) :
    SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (lowerShear w)=lowerShear (w:ZMod n) := by
  ext i j
  change (((!![1,0;w,1]) i j):ZMod n)=_
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

private theorem upper_zero {R : Type*} [CommRing R] : upperShear (0:R)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear]

private theorem lower_zero {R : Type*} [CommRing R] : lowerShear (0:R)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

/-- Chinese remainder independence for the actual image of Γ₀(M). -/
theorem pairReduction_surjective {r e M m : ℕ} [Fact r.Prime] (he : 0<e)
    (dvd : M∣m) (cop : r.Coprime m) : Function.Surjective (pairReduction r e M m) := by
  let f := pairReduction r e M m
  let H := f.range.comap (MonoidHom.inl SL(2,ZMod (r^e)) (levelImage M m))
  have inl_mem : H=⊤ := by
    apply local_shears_generate he
    · intro t
      obtain ⟨w,wm,wt⟩ := lift_coefficient cop t
      let g : Gamma0 M := ⟨upperShear w,Gamma0_mem.mpr (by change ((0:ℤ):ZMod M)=0; simp)⟩
      refine ⟨g,Prod.ext ?_ (Subtype.ext ?_)⟩
      · change SpecialLinearGroup.map _ (upperShear w)=upperShear t
        rw [cast_upper,wt]
      · change SpecialLinearGroup.map _ (upperShear w)=1
        rw [cast_upper,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr wm,upper_zero]
    · intro t
      obtain ⟨w,wm,wt⟩ := lift_coefficient cop t
      let g : Gamma0 M := ⟨lowerShear w,Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
        ((Int.natCast_dvd_natCast.mpr dvd).trans wm))⟩
      refine ⟨g,Prod.ext ?_ (Subtype.ext ?_)⟩
      · change SpecialLinearGroup.map _ (lowerShear w)=lowerShear t
        rw [cast_lower,wt]
      · change SpecialLinearGroup.map _ (lowerShear w)=1
        rw [cast_lower,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr wm,lower_zero]
  rintro ⟨a,b⟩
  obtain ⟨g,hg⟩ := b.property
  have h : a*(f g).1⁻¹∈H := inl_mem ▸ Subgroup.mem_top _
  obtain ⟨k,hk⟩ := h
  refine ⟨k*g,?_⟩
  change f (k*g)=_
  rw [map_mul,hk]
  apply Prod.ext
  · exact inv_mul_cancel_right _ _
  · exact Subtype.ext (by change 1*(reduceOn M m g)=b.val; rwa [one_mul])

theorem levelProjection_surjective {r e M m : ℕ} [Fact r.Prime] (he : 0<e)
    (dvd : M∣m) (cop : r.Coprime m) : Function.Surjective (levelProjection r e M m) :=
  (QuotientGroup.mk'_surjective _).comp (pairReduction_surjective he dvd cop)

theorem levelProjection_mem_borel {r e M m : ℕ} [Fact r.Prime] (he : 0<e) (g : Gamma0 M) :
    levelProjection r e M m g∈borelProduct he M m ↔ g.val∈descentSubgroup M r := by
  let ρ := projectivize r e M m
  let B := ((lowerBorel r).comap (slResidue he)).prod (⊤ : Subgroup (levelImage M m))
  have ker : ρ.ker≤B := by
    rw [QuotientGroup.ker_mk']
    rintro z (rfl|rfl)
    · exact B.one_mem
    · refine ⟨?_,Subgroup.mem_top _⟩
      change residueHom he ((-1:SL(2,ZMod (r^e))) 0 1)=0
      simp [SpecialLinearGroup.coe_neg]
  change pairReduction r e M m g ∈ (B.map ρ).comap ρ ↔ _
  rw [Subgroup.comap_map_eq_self ker]
  have coe_cast : residueHom he (((g.val 0 1:ℤ):ZMod (r^e)))=(g.val 0 1:ZMod r) := map_intCast .. 
  change (residueHom he (((g.val 0 1:ℤ):ZMod (r^e)))=0 ∧ _) ↔ (g.val∈Gamma0 M ∧ _)
  rw [coe_cast]
  exact ⟨fun h ↦ ⟨g.property,h.1⟩,fun h ↦ ⟨h.2,Subgroup.mem_top _⟩⟩

end OggCES.J0.DyadicCohomology

