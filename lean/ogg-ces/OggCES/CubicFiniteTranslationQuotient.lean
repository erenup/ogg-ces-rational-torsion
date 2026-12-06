import OggCES.CubicDescentSubgroup

/-! # The finite translation quotient modulo scalar signs -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter CongruenceSubgroup Matrix
open scoped MatrixGroups

/-- The two scalar signs in the finite special linear group. They can coincide. -/
def scalarSigns (m : ℕ) : Subgroup SL(2,ZMod m) where
  carrier := {g | g.val = 1 ∨ g.val = -1}
  one_mem' := Or.inl rfl
  mul_mem' {g h} hg hh := by
    change g.val*h.val = 1 ∨ g.val*h.val = -1
    rcases hg with pos | neg <;> rcases hh with pos' | neg' <;> simp [*]
  inv_mem' {g} hg := by
    have sq : g*g = 1 := by
      apply Subtype.ext
      change g.val*g.val = 1
      rcases hg with pos | neg <;> simp [*]
    rwa [show g⁻¹=g from inv_eq_of_mul_eq_one_right sq]

instance (m : ℕ) : (scalarSigns m).Normal where
  conj_mem n hn g := by
    have ident : g.val*g⁻¹.val=1 := congrArg Subtype.val (mul_inv_cancel g)
    change g.val*n.val*g⁻¹.val=1 ∨ g.val*n.val*g⁻¹.val= -1
    rcases hn with pos | neg
    · exact Or.inl (by rw [pos,mul_one,ident])
    · exact Or.inr (by rw [neg,mul_neg_one,neg_mul,ident])

/-- Reduction of Γ₀(M) in SL₂(ℤ/m)/{±I}. -/
def signedReduction (M m : ℕ) := (QuotientGroup.mk' (scalarSigns m)).comp (reduceOn M m)

abbrev imageMap (M m : ℕ) := (signedReduction M m).rangeRestrict

private theorem trivial_kernel {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) :
    (imageMap M m).ker ≤ (upperCharacter M).ker := by
  intro g mem
  have eqn : ((reduceOn M m g : SL(2,ZMod m)) : SL(2,ZMod m) ⧸ scalarSigns m) = 1 :=
    congrArg Subtype.val ((imageMap M m).mem_ker.mp mem)
  have off : (g.val 0 1 : ZMod m) = 0 := by
    rcases (QuotientGroup.eq_one_iff _).mp eqn with hp | hn
    · exact (congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) ↦ A 0 1) hp).trans (by simp)
    · exact (congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod m) ↦ A 0 1) hn).trans (by simp)
  apply (kernel_iff three g).mpr
  exact ⟨g.property,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (3:ℤ) ∣ (m:ℤ) by exact_mod_cast three.trans div).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp off))⟩

/-- The paper's character on Q, the actual finite image of Γ₀(M). -/
def finiteTranslation {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) :
    (signedReduction M m).range →* Exponents :=
  (imageMap M m).liftOfSurjective (signedReduction M m).rangeRestrict_surjective
    ⟨upperCharacter M,trivial_kernel three div⟩

theorem finiteTranslation_apply {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) (g : Gamma0 M) :
    finiteTranslation three div (imageMap M m g) = upperCharacter M g :=
  MonoidHom.liftOfRightInverse_comp_apply .. 

theorem finiteTranslation_onto {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) :
    Function.Surjective (finiteTranslation three div) := by
  intro x
  obtain ⟨g,eqn⟩ := translation_onto M x
  exact ⟨imageMap M m g,(finiteTranslation_apply three div g).trans eqn⟩

/-- The finite image Q' of the divided-coordinate subgroup is the kernel. -/
theorem finiteTranslation_kernel {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) :
    (finiteTranslation three div).ker =
      ((descentSubgroup M 3).comap (Gamma0 M).subtype).map (imageMap M m) := by
  ext q
  constructor
  · intro hq
    obtain ⟨g,rfl⟩ := (signedReduction M m).rangeRestrict_surjective q
    exact ⟨g,(kernel_iff three g).mp ((finiteTranslation_apply three div g).symm.trans hq),rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact (finiteTranslation_apply three div g).trans ((kernel_iff three g).mpr hg)

/-- Lemma charGp(a). The quotient is cyclic of order three and the image
of the translation represents the exponent one under this isomorphism. -/
theorem finite_translation_quotient {M m : ℕ} (three : 3 ∣ M) (div : M ∣ m) :
    ∃ e : (signedReduction M m).range ⧸ (finiteTranslation three div).ker ≃* Exponents,
      e (QuotientGroup.mk (imageMap M m (translation M))) = Multiplicative.ofAdd (1:ZMod 3) :=
  ⟨QuotientGroup.quotientKerEquivOfSurjective _ (finiteTranslation_onto three div),
    (finiteTranslation_apply three div _).trans (translation_value M)⟩

end OggCES.J0.CubicDescent
