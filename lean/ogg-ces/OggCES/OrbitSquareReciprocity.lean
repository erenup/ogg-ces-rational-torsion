import OggCES.OrbitKummerAction
import OggCES.FiniteLevelReciprocity

/-! Finite-level determinant-square reciprocity for the actual all-level
j-orbit field and the algebraic complex constants. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Matrix CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal

/-- Choose the cyclotomic automorphism in the actual algebraic constants,
with square determinant at the given composite level and fourth-power
action on *every* ℓ-th root of unity. -/
theorem exists_square_determinant (m : ℕ+) {ℓ : ℕ} (hp : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (dvd : ℓ ∣ (m:ℕ)) :
    ∃ (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (a : (ZMod m)ˣ),
      ((ZMod.unitsMap dvd a : (ZMod ℓ)ˣ) : ZMod ℓ) = 2 ∧ levelDeterminant m σ = a^2 ∧
      ∀ ζ : algebraicConstants, ζ^ℓ=1 → σ ζ = ζ^4 := by
  let _ : NeZero (m:ℕ) := ⟨m.property.ne'⟩
  let _ : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨AlgebraicClosure.isAlgClosed _, AlgebraicClosure.isAlgebraic _⟩
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let e := IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) algebraicConstants
  obtain ⟨a,χ,red,cycl,four⟩ := exists_cyclotomic_square m.property hp h5 dvd
  let σ := (e.symm.trans χ).trans e
  have trans {n k : ℕ} (act : ∀ x : AlgebraicClosure ℚ, x^n=1 → χ x = x^k)
      (z : algebraicConstants) (hz : z^n=1) : σ z = z^k := by
    have h := act (e.symm z) (by rw [← map_pow,hz,map_one])
    simpa only [σ,AlgEquiv.trans_apply,map_pow,AlgEquiv.apply_symm_apply] using congrArg e h
  refine ⟨σ,a,red,?_,trans four⟩
  apply Units.ext
  apply ZMod.val_injective
  apply (algebraicPhase_primitive m).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact ((algebraicPhase_primitive m).autToPow_spec ℚ σ).trans
    (trans cycl _ (algebraicPhase_primitive m).pow_eq_one)

private theorem matrix_test {m : ℕ} (d : (ZMod m)ˣ) (g h : SL(2,ℤ)) :
    determinantConjugate d g h ↔ Reciprocity.determinantDiagonal d * (reduceSL m h).val =
      (reduceSL m g).val * Reciprocity.determinantDiagonal d := by
  have ent (k : SL(2,ℤ)) (i j : Fin 2) : (reduceSL m k) i j = (k i j : ZMod m) := rfl
  rw [← Matrix.ext_iff]
  simp [determinantConjugate, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Reciprocity.determinantDiagonal,ent,mul_comm,eq_comm,and_assoc]

/-- Any one integral lift of the torus realizes conjugation by the square
determinant for *all* integral matrices at once. -/
theorem square_inner_at_level {m : ℕ} (a : (ZMod m)ˣ) {t : SL(2,ℤ)}
    (lift : reduceSL m t = Reciprocity.torus a) (g : SL(2,ℤ)) :
    determinantConjugate (a^2) g (t⁻¹*g*t) := by
  apply (matrix_test _ _ _).mpr
  rw [Reciprocity.determinant_square,← lift,Matrix.smul_mul,Matrix.mul_smul]
  apply congrArg (a.val • ·)
  have h : t*(t⁻¹*g*t) = g*t := by group
  let φ : SL(2,ℤ) →* Matrix (Fin 2) (Fin 2) (ZMod m) := SpecialLinearGroup.coeMonoidHom.comp (reduceSL m)
  calc φ t * φ (t⁻¹*g*t) = φ (t*(t⁻¹*g*t)) := (map_mul φ _ _).symm
       _ = φ (g*t) := congrArg φ h
       _ = φ g * φ t := map_mul φ _ _

private theorem conjugate_unique {m : ℕ} {d : (ZMod m)ˣ} {g g' h h' : SL(2,ℤ)}
    (eqn : reduceSL m g = reduceSL m g') (a : determinantConjugate d g h) (b : determinantConjugate d g' h') :
    reduceSL m h = reduceSL m h' := by
  have e (i j : Fin 2) : (g i j : ZMod m) = g' i j := congrArg (fun M : SL(2,ZMod m) ↦ M i j) eqn
  obtain ⟨a0,a1,a2,a3⟩ := a
  obtain ⟨b0,b1,b2,b3⟩ := b
  ext i j
  change (h i j : ZMod m) = h' i j
  fin_cases i <;> fin_cases j
  · exact a0.symm.trans ((e 0 0).trans b0)
  · exact a1.symm.trans ((congrArg (d.val * ·) (e 0 1)).trans b1)
  · apply d.isUnit.mul_right_inj.mp
    exact a2.symm.trans ((e 1 0).trans b2)
  · exact a3.symm.trans ((e 1 1).trans b3)

private theorem restrictions_eq {F : Type*} [Field F] {S T : Subfield F} {a b : S} {x y : T}
    (ha : a.val = x.val) (hb : b.val = y.val) (eqn : x = y) : a = b :=
  Subtype.ext (ha.trans ((congrArg Subtype.val eqn).trans hb.symm))

/-- Finite-level specialization of completed reciprocity. Only the Galois
image must be fixed by the indicated principal congruence subgroup. -/
theorem orbit_reciprocity_at_level {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (g h : SL(2,ℤ)) (rel : determinantConjugate (levelDeterminant m σ) g h)
    (y : orbitTower) (fixed : Subfield.inclusion orbitTower_le (orbitGalois σ y) ∈ principalFixed m) :
    orbitGalois σ (orbitRightSlash g y) =
      orbitRightSlash h (orbitGalois σ y) := by
  let s := integralToCompletion g
  have rep : reduceSL m (liftAt s m) = reduceSL m g :=
    (matrix_class_iff m _ _).mp (liftAt_represents s m)
  have choice : QuotientGroup.mk' (Gamma m) h = (determinantTwist σ s).val m :=
    (matrix_class_iff m _ _).mpr (conjugate_unique rep.symm rel (determinantLiftAt_spec σ s m))
  refine (orbit_completed_reciprocity σ s y).trans ?_
  refine restrictions_eq (S := orbitTower) (T := tower)
    (orbit_completed_val (determinantTwist σ s) (orbitGalois σ y))
    (orbit_completed_val (integralToCompletion h) (orbitGalois σ y)) ?_
  rw [completedSlash_at_level _ fixed choice,completedSlash_integral]

private theorem opposite_conjugation {m : ℕ} (d : (ZMod m)ˣ) {g h : SL(2,ℤ)}
    (rel : determinantConjugate d⁻¹ g h) : determinantConjugate d h g := by
  obtain ⟨a,b,c,e⟩ := rel
  exact ⟨a.symm,by rw [← b,← mul_assoc]; simp,by rw [c,← mul_assoc]; simp,e.symm⟩

private theorem lower_conjugation {n m : ℕ+} (p : (n:ℕ) ∣ (m:ℕ))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) {g h : SL(2,ℤ)}
    (rel : determinantConjugate (levelDeterminant m σ) g h) :
    determinantConjugate (levelDeterminant n σ) g h := by
  have phase : ZMod.castHom p (ZMod n) (levelDeterminant m σ).val = (levelDeterminant n σ).val :=
    congrArg Units.val (levelDeterminant_compatible p σ)
  obtain ⟨a,b,c,d⟩ := rel
  exact ⟨by simpa using congrArg (ZMod.castHom p (ZMod n)) a,
    by simpa only [map_intCast,map_mul,phase] using congrArg (ZMod.castHom p (ZMod n)) b,
    by simpa only [map_intCast,map_mul,phase] using congrArg (ZMod.castHom p (ZMod n)) c,
    by simpa using congrArg (ZMod.castHom p (ZMod n)) d⟩

/-- Every absolute coefficient automorphism preserves every principal fixed
level of the j-orbit field, with no a priori common fixed level. -/
theorem orbitGalois_mem_principalFixed {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {y : orbitTower} (hy : Subfield.inclusion orbitTower_le y ∈ principalFixed m) :
    Subfield.inclusion orbitTower_le (orbitGalois σ y) ∈ principalFixed m := by
  obtain ⟨n,hn⟩ := exists_principal_fixed (Subfield.inclusion orbitTower_le (orbitGalois σ y))
  let L := m*n
  have dm : (m:ℕ) ∣ (L:ℕ) := dvd_mul_right _ _
  have dn : (n:ℕ) ∣ (L:ℕ) := dvd_mul_left _ _
  have level := principalFixed_le dn hn
  intro g hg
  obtain ⟨h,rel⟩ := exists_determinant_lift L.property.ne' (levelDeterminant L σ)⁻¹ g
  have R := opposite_conjugation (levelDeterminant L σ) rel
  obtain ⟨r0,r1,r2,r3⟩ := lower_conjugation dm σ R
  obtain ⟨g0,g1,g2,g3⟩ := Gamma_mem.mp hg
  have hh : h ∈ Gamma m := Gamma_mem.mpr ⟨r0.trans g0,
    (levelDeterminant m σ).isUnit.mul_right_inj.mp (by simpa only [mul_zero] using r1.trans g1),
    by simpa only [g2,mul_zero] using r2,r3.trans g3⟩
  have keep : orbitRightSlash h y = y := (Subfield.inclusion orbitTower_le).injective
    ((orbitRightSlash_inclusion h y).trans (hy h hh))
  have e := orbit_reciprocity_at_level σ h g R y level
  rw [keep] at e
  rw [← orbitRightSlash_inclusion,← e]

/-- Simultaneous square determinant, upper/lower congruences, and inner
reciprocity on all elements of the orbit tower with Galois image at level m. -/
theorem exists_inner_fourth_power (m : ℕ+) {N ℓ : ℕ} (dN : N ∣ (m:ℕ))
    (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) (dl : ℓ ∣ (m:ℕ)) :
    ∃ (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (a : (ZMod m)ˣ) (t : Gamma0 N),
      ((ZMod.unitsMap dl a : (ZMod ℓ)ˣ) : ZMod ℓ) = 2 ∧
      levelDeterminant m σ = a^2 ∧ (∀ ζ : algebraicConstants, ζ^ℓ=1 → σ ζ = ζ^4) ∧
      (t.val 0 1 : ZMod m) = 0 ∧ reduceSL m t.val = Reciprocity.torus a ∧
      ∀ g : SL(2,ℤ), determinantConjugate (levelDeterminant m σ) g (t.val⁻¹*g*t.val) ∧
        ∀ y : orbitTower, Subfield.inclusion orbitTower_le (orbitGalois σ y) ∈ principalFixed m →
          orbitGalois σ (orbitRightSlash g y) =
            orbitRightSlash (t.val⁻¹*g*t.val) (orbitGalois σ y) := by
  obtain ⟨σ,a,red,det,act⟩ := exists_square_determinant m hp h5 dl
  obtain ⟨t,upper,eqn⟩ := Reciprocity.torus_lift m.property.ne' a N m dN dvd_rfl
  have lift : reduceSL m t.val = Reciprocity.torus a := Subtype.ext eqn
  refine ⟨σ,a,t,red,det,act,upper,lift,fun g ↦ ?_⟩
  have rel := det ▸ square_inner_at_level a lift g
  exact ⟨rel,orbit_reciprocity_at_level σ g _ rel⟩

end OggCES.J0.CongruenceFourier
