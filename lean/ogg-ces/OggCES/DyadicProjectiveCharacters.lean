import OggCES.DyadicModularSchur

/-! # Characters of the projective central product in Step 3 of D2 -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups

def imageInProjective (r e M m : ℕ) : levelImage M m →* projectiveProduct r e M m :=
  (projectivize r e M m).comp (MonoidHom.inr _ _)

def localInProjective (r e M m : ℕ) : SL(2,ZMod (r^e)) →* projectiveProduct r e M m :=
  (projectivize r e M m).comp (MonoidHom.inl _ _)

theorem projective_character_local {r e M m : ℕ} [Fact r.Prime] (he : 0<e) (odd : Odd r)
    (χ : projectiveProduct r e M m →* Mu) : χ.comp (localInProjective r e M m)=1 :=
  sl_no_two_character he odd mu_is_two_group _

theorem projective_character_value {r e M m : ℕ} [Fact r.Prime] (he : 0<e) (odd : Odd r)
    (χ : projectiveProduct r e M m →* Mu) (a : SL(2,ZMod (r^e))) (b : levelImage M m) :
    χ (projectivize r e M m (a,b))=χ (imageInProjective r e M m b) := by
  have split : projectivize r e M m (a,b)=localInProjective r e M m a*imageInProjective r e M m b := by
    change projectivize r e M m (a,b)=projectivize r e M m (a,1)*projectivize r e M m (1,b)
    rw [← map_mul]
    simp
  have one : χ (localInProjective r e M m a)=1 := DFunLike.congr_fun (projective_character_local he odd χ) a
  rw [split,map_mul,one,one_mul]

theorem projective_character_at_sign {r e M m : ℕ} [Fact r.Prime] (he : 0<e) (odd : Odd r)
    (χ : projectiveProduct r e M m →* Mu) : χ (imageInProjective r e M m (imageSign M m))=1 := by
  have signProj : projectivize r e M m (diagonalSign r e M m)=1 := QuotientGroup.eq_one_iff _ |>.mpr (Or.inr rfl)
  rw [← projective_character_value he odd χ (-1),show ((-1:SL(2,ZMod (r^e))),imageSign M m)=diagonalSign r e M m from rfl,
    signProj,map_one]

/-- Precisely the characters of the complementary factor trivial at the
common sign extend, and this formula describes the extension on every coset. -/
def extendComplement {r e M m : ℕ} (χ : levelImage M m →* Mu) (sign : χ (imageSign M m)=1) :
    projectiveProduct r e M m →* Mu :=
  QuotientGroup.lift (diagonalSigns r e M m) (χ.comp (MonoidHom.snd _ _)) (by
    rintro z (rfl|rfl)
    · exact map_one _
    · exact sign)

theorem extendComplement_image {r e M m : ℕ} (χ : levelImage M m →* Mu) (sign : χ (imageSign M m)=1)
    (h : levelImage M m) : extendComplement (r:=r) (e:=e) χ sign (imageInProjective r e M m h)=χ h := rfl

theorem projective_restriction_injective {r e M m : ℕ} [Fact r.Prime] (he : 0<e) (odd : Odd r) :
    Function.Injective (fun χ : projectiveProduct r e M m →* Mu ↦ χ.comp (borelProduct he M m).subtype) := by
  intro χ ψ eqn
  apply MonoidHom.ext
  intro q
  obtain ⟨⟨a,b⟩,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns r e M m) q
  rw [show QuotientGroup.mk' (diagonalSigns r e M m) (a,b)=projectivize r e M m (a,b) from rfl,
    projective_character_value he odd,projective_character_value he odd]
  exact DFunLike.congr_fun eqn (imageInBorel he M m b)

/-- Correcting a character of Q' by a character of Q leaves either the
trivial character or the specified eta character on the complementary factor. -/
theorem normalize_complement {r e M m : ℕ} [Fact r.Prime] (he : 0<e)
    (ψ : levelImage M m →* Mu) (atSign : ψ (imageSign M m)=muSign)
    (κ : borelProduct (r:=r) he M m →* Mu) :
    ∃ lift : projectiveProduct r e M m →* Mu,
      (κ.comp (imageInBorel he M m))/(lift.comp (imageInProjective r e M m))=1 ∨
      (κ.comp (imageInBorel he M m))/(lift.comp (imageInProjective r e M m))=ψ := by
  let c := κ.comp (imageInBorel he M m)
  have sq : c (imageSign M m)^2=1 := by
    rw [← map_pow,show imageSign M m^2=1 from congrArg Prod.snd (diagonalSign_square r e M m),map_one]
  rcases mu_square_one _ sq with h|h
  · refine ⟨extendComplement c h,Or.inl ?_⟩
    apply MonoidHom.ext
    intro x
    change c x/c x=1
    exact div_self' _
  · have sign : (c/ψ) (imageSign M m)=1 := by simp [h,atSign]
    refine ⟨extendComplement (c/ψ) sign,Or.inr ?_⟩
    apply MonoidHom.ext
    intro x
    change c x/(c x/ψ x)=ψ x
    simp

end OggCES.J0.DyadicCohomology

