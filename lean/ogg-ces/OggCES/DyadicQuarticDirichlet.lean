import OggCES.DyadicParabolicRelations
import OggCES.DyadicEtaTransformation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Two-primary congruence characters at odd levels

Reflection by diag(-1,1) suffices for the Dirichlet factor to be
quadratic. This is the complex conjugation case of Galois compatibility. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

theorem etaSixCharacter_four (g : SL(2,ℤ)) : (etaSixCharacter g)^4 = 1 := by
  apply Units.ext
  change (Complex.I^(quarticExponent g).val)^4 = 1
  rw [pow_right_comm,Complex.I_pow_four,one_pow]

theorem etaSixCharacter_negative : etaSixCharacter (-1) = -1 := by
  apply Units.ext
  change Complex.I^(quarticExponent (-1)).val = -1
  rw [quartic_neg_one]
  exact Complex.I_sq

/-- Every congruence character of two-power exponent on Γ₀(N), with N
odd, is a power of the quartic eta character times a Dirichlet character. -/
theorem dyadic_character_dirichlet {N m k : ℕ} (np : 0 < N) (odd : Odd N) (mp : 0 < m)
    (χ : Gamma0 N →* ℂˣ) (period : CongruenceAt m χ) (kill : ∀ g, (χ g)^(2^k)=1) :
    ∃ (a : ℕ) (φ : (ZMod N)ˣ →* ℂˣ), a < 4 ∧
      ∀ g : Gamma0 N, χ g = (etaSixCharacter g.val)^a * φ (diagonalUnit N g) := by
  let ω := etaSixCharacter.comp (Gamma0 N).subtype
  have four := (dyadic_parabolic_constraints odd mp χ period kill).1
  obtain ⟨a,ha,ev⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one
    (show ((χ (translation N) : ℂˣ) : ℂ)^4=1 from congrArg Units.val four)
  have tval : (ω (translation N))^a = χ (translation N) := by
    apply Units.ext
    change (Complex.I^(quarticExponent T).val)^a = _
    rw [quartic_T,show (1:ZMod 4).val=1 by decide,pow_one]
    exact ev
  let η := χ / ω^a
  have value (g : Gamma0 N) : η g = χ g / (ω g)^a := rfl
  have atT : η (translation N)=1 := by rw [value,tval,div_self']
  have per : CongruenceAt (4*m) η := by
    intro g hg
    have one := period g (TraceCongruence.gamma_anti (dvd_mul_left m 4) hg)
    have qu := quartic_principal (TraceCongruence.gamma_anti (dvd_mul_right 4 m) hg)
    have wo : ω g = 1 := by apply Units.ext; change Complex.I^(quarticExponent g.val).val=1; simp [qu]
    rw [value,one,wo,one_pow,div_one]
  have tors (g : Gamma0 N) : (η g)^(2^(k+2))=1 := by
    rw [value,div_pow,pow_add,pow_mul,kill,one_pow]
    have fourth : ((ω g)^a)^4=1 := by rw [pow_right_comm,show (ω g)^4=1 from etaSixCharacter_four _,one_pow]
    rw [Nat.mul_comm,pow_mul,show 2^2=4 by decide,fourth,one_pow,div_one]
  have p := Nat.mul_pos (by decide : 0<4) mp
  have atL := (dyadic_parabolic_constraints odd p η per tors).2 atT
  obtain ⟨φ,hφ⟩ := character_of_trivial_parabolics np p η per atT atL
  refine ⟨a,φ,ha,fun g ↦ ?_⟩
  have eqn : φ (diagonalUnit N g) = η g := DFunLike.congr_fun hφ g
  change χ g = (ω g)^a * _
  rw [eqn,value,mul_comm,div_mul_cancel]

/-- For a Galois-compatible character of two-power order the Dirichlet
factor is quadratic. Its value at -1 is determined by the quartic exponent
when the original character acts trivially on the central negative identity. -/
theorem reflected_dyadic_character {N m k : ℕ} (np : 0 < N) (odd : Odd N) (mp : 0 < m)
    (χ : Gamma0 N →* ℂˣ) (period : CongruenceAt m χ) (kill : ∀ g, (χ g)^(2^k)=1)
    (reflected : χ.comp (reflectGammaZero N) = χ⁻¹) (central : χ (negativeId N)=1) :
    ∃ (a : ℕ) (φ : (ZMod N)ˣ →* ℂˣ), a < 4 ∧ (∀ u, (φ u)^2=1) ∧ φ (-1) = (-1)^a ∧
      ∀ g : Gamma0 N, χ g = (etaSixCharacter g.val)^a * φ (diagonalUnit N g) := by
  obtain ⟨a,φ,ha,law⟩ := dyadic_character_dirichlet np odd mp χ period kill
  have refl (g : Gamma0 N) : etaSixCharacter (reflectGammaZero N g).val = (etaSixCharacter g.val)⁻¹ :=
    DFunLike.congr_fun (modular_reflection etaSixCharacter) g.val
  have diag (g : Gamma0 N) : diagonalUnit N (reflectGammaZero N g) = diagonalUnit N g := Units.ext rfl
  refine ⟨a,φ,ha,?_,?_,law⟩
  · intro u
    obtain ⟨g,rfl⟩ := diagonalUnit_surjective np u
    have h : χ (reflectGammaZero N g) = (χ g)⁻¹ := DFunLike.congr_fun reflected g
    rw [law,law,refl,diag,inv_pow,_root_.mul_inv_rev,mul_comm _ ((etaSixCharacter g.val)^a)⁻¹] at h
    have sq := mul_left_cancel h
    simpa only [pow_two] using (eq_inv_iff_mul_eq_one.mp sq)
  · have d : diagonalUnit N (negativeId N) = -1 := by apply Units.ext; change ((-1:ℤ):ZMod N) = -1; simp
    have eqn := (law (negativeId N)).symm.trans central
    rw [d,show (negativeId N).val = -1 from rfl,etaSixCharacter_negative] at eqn
    have h := eq_inv_of_mul_eq_one_right (by simpa only [mul_comm] using eqn)
    simpa only [← inv_pow,inv_neg,inv_one] using h

end OggCES.J0.DyadicCharacter

