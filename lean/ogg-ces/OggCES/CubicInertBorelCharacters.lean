import OggCES.DyadicBorelCharacters
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Cubic characters of the Borel at primes congruent to two modulo three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix DyadicCohomology
open scoped MatrixGroups

variable {r e : ℕ} [pr : Fact r.Prime]

private theorem three_nonzero (inert : r%3=2) : (3 : ZMod r) ≠ 0 := by
  have ne : r≠3 := by omega
  exact fun z => ne ((Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp z))

private theorem lift_cube_one (he : 0<e) (inert : r%3=2) (g : SL(2,ZMod (r^e)))
    (res : slResidue he g=1) (cube : g^3=1) : g=1 := by
  let π := residueHom (p:=r) he
  let A := g.val
  have modA : π.mapMatrix A=1 := congrArg Subtype.val res
  let B := A^2+A+1
  have unit : IsUnit B := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply (residue_ne_zero_iff_unit he _).mp
    change π B.det≠0
    rw [RingHom.map_det]
    have modB : π.mapMatrix B=(3 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
      change π.mapMatrix (A^2+A+1)=_
      rw [map_add,map_add,map_pow,map_one,modA,one_pow]
      norm_num
    rw [modB,det_fin_two]
    simpa [Matrix.ofNat_apply,Fin.isValue] using (mul_ne_zero (three_nonzero inert) (three_nonzero inert))
  have eqn : A^3=1 := congrArg Subtype.val cube
  have prod : (A-1)*B=0 := by
    calc
      _ = A^3-1 := by dsimp only [B]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr eqn
  exact Subtype.ext (sub_eq_zero.mp (unit.mul_left_eq_zero.mp prod))

/-- The full preimage of the lower Borel modulo r in SL₂(ℤ/r^e) has
order prime to three, including r=2. -/
theorem local_borel_three_coprime (he : 0<e) (inert : r%3=2) :
    Nat.Coprime 3 (Nat.card (localBorel (r:=r) he)) := by
  let _ : NeZero (r^e) := ⟨(pow_pos pr.out.pos _).ne'⟩
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro div
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G:=localBorel (r:=r) he) 3 div
  have cube : g^3=1 := hg ▸ pow_orderOf_eq_one g
  let d := borelDiagonal he g
  have dc : d^3=1 := by change (borelDiagonal he g)^3=1; rw [← map_pow,cube,map_one]
  have cop : Nat.Coprime 3 (r-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have diag : d=1 := (pow_eq_one_iff_of_coprime cop).mp ⟨dc,ZMod.units_pow_card_sub_one_eq_one r d⟩
  let s := slResidue he g.val
  have zero : s 0 1=0 := g.property
  have dd : s 1 1=1 := congrArg Units.val diag
  have det := (det_fin_two s.val).symm.trans s.property
  have aa : s 0 0=1 := by simpa only [zero,dd,mul_one,zero_mul,sub_zero] using det
  have sc : s^3=1 := by
    change (slResidue he g.val)^3=1
    rw [← map_pow,show g.val^3=1 from congrArg Subtype.val cube,map_one]
  have eqn := congrArg (fun t : SL(2,ZMod r) => t 1 0) sc
  have off : (3 : ZMod r) * s 1 0=0 := by
    have triple : s 1 0+(s 1 0+s 1 0)=0 := by
      simpa [pow_succ,Matrix.mul_apply,SpecialLinearGroup.coe_mul,Fin.sum_univ_two,aa,dd,zero,
        add_assoc] using eqn
    linear_combination triple
  have low := (mul_eq_zero.mp off).resolve_left (three_nonzero inert)
  have one : s=1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [aa,dd,zero,low]
  have trivial : g=1 := Subtype.ext (lift_cube_one he inert g.val one (congrArg Subtype.val cube))
  simp [trivial] at hg

private def localIntoBorel (he : 0<e) (M m : ℕ) : localBorel (r:=r) he →* borelProduct (r:=r) he M m :=
  (((projectivize r e M m).comp (MonoidHom.inl _ _)).comp (localBorel he).subtype).codRestrict _ fun x =>
    ⟨(x.val,1),⟨x.property,Subgroup.mem_top _⟩,rfl⟩

/-- Every cubic character on the Borel extends across the projective
congruence quotient at an inert prime. -/
theorem inert_borel_character_extension (he : 0<e) (inert : r%3=2) (M m : ℕ)
    {A : Type*} [CommGroup A] (cube : ∀ a : A, a^3=1) (χ : borelProduct (r:=r) he M m →* A) :
    ∃ ψ : projectiveProduct r e M m →* A, ψ.comp (borelProduct he M m).subtype=χ := by
  let _ : NeZero (r^e) := ⟨(pow_pos pr.out.pos _).ne'⟩
  let c := χ.comp (imageInBorel (r:=r) he M m)
  have sign : c (imageSign M m)=1 := by
    have sq : c (imageSign M m)^2=1 := by
      rw [← map_pow,show imageSign M m^2=1 from congrArg Prod.snd (diagonalSign_square r e M m),map_one]
    exact (pow_eq_one_iff_of_coprime (show Nat.Coprime 2 3 by decide)).mp ⟨sq,cube _⟩
  let ψ := QuotientGroup.lift (diagonalSigns r e M m) (c.comp (MonoidHom.snd _ _)) (by
    rintro z (rfl|rfl)
    · exact map_one _
    · exact sign)
  have kill (u : localBorel (r:=r) he) : χ (localIntoBorel he M m u)=1 := by
    let f := χ.comp (localIntoBorel (r:=r) he M m)
    have eqn : f u^(Nat.card (localBorel (r:=r) he))=1 := by rw [← map_pow,pow_card_eq_one',map_one]
    exact (pow_eq_one_iff_of_coprime (local_borel_three_coprime he inert)).mp ⟨cube _,eqn⟩
  refine ⟨ψ,MonoidHom.ext (fun h => ?_)⟩
  obtain ⟨⟨a,b⟩,mem,img⟩ := h.property
  let u : localBorel (r:=r) he := ⟨a,mem.1⟩
  have prod : h=localIntoBorel he M m u*imageInBorel he M m b := by
    apply Subtype.ext
    change h.val=projectivize r e M m (a,1)*projectivize r e M m (1,b)
    rw [← map_mul,← img]
    simp
  rw [prod,map_mul,map_mul,kill,one_mul]
  change c 1*c b=c b
  rw [map_one,one_mul]

end OggCES.J0.CubicDescent

