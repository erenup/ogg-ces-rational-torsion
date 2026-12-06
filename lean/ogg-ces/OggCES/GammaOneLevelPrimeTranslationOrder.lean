import OggCES.GammaOneTowerRootAtInfinity
import OggCES.GammaOneCharacterExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Translation in a congruence character of Γ₁(p) of p-power order -/

noncomputable section
namespace OggCES.J1.Fourier
open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup Matrix
open OggCES.J0 CongruenceFourier OggCES.J1.Cuspidal OggCES.J1.Dilation
open scoped MatrixGroups

/-- The translation of width one in Γ₁(N). -/
def gammaOneTranslation (N : ℕ) : Gamma1 N :=
  ⟨T,by rw [Gamma1_mem]; simp [T]⟩

/-- In any congruence character of Γ₁(p), if the value on translation is
killed by p² then it is already killed by p. -/
theorem translation_p_order {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    {A : Type*} [CommGroup A] (χ : Gamma1 p →* A) {t : ℕ} (ht : 0<t)
    (period : ∀ g : Gamma1 p, g.val ∈ Gamma t → χ g = 1)
    (tors : (χ (gammaOneTranslation p))^(p^2) = 1) : (χ (gammaOneTranslation p))^p = 1 := by
  let c := ordCompl[p] t
  let m := p*t
  let a := 1+p*c
  have hp := (Fact.out : p.Prime)
  have cp : p.Coprime c := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp ht.ne')
  have ap : a.Coprime p := (Nat.coprime_add_mul_left_left 1 p c).mpr (Nat.coprime_one_left p)
  have ac : a.Coprime c := (Nat.coprime_add_mul_right_left 1 c p).mpr (Nat.coprime_one_left c)
  have at' : a.Coprime t := by
    have eqn : p^(t.factorization p)*c = t := Nat.ordProj_mul_ordCompl_eq_self t p
    rw [← eqn]
    exact (ap.pow_right _).mul_right ac
  have am : a.Coprime m := ap.mul_right at'
  let d := a.gcdA m
  let b := a.gcdB m
  have det : (a : ℤ)*d + (m : ℤ)*b = 1 := by
    have e := Nat.gcd_eq_gcd_ab a m
    rw [am.gcd_eq_one,Nat.cast_one] at e
    exact e.symm
  let g : SL(2,ℤ) := ⟨!![(a : ℤ),-b;(m : ℤ),d],by
    rw [Matrix.det_fin_two]
    change (a : ℤ)*d- -b*(m : ℤ) = 1
    linear_combination det⟩
  have a1 : (a : ZMod p) = 1 := by simp [a]
  have m0 : (m : ZMod p) = 0 := by simp [m]
  have d1 : (d : ZMod p) = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,a1,m0,one_mul,zero_mul,add_zero] using
      congrArg (Int.cast (R:=ZMod p)) det
  let D : Gamma1 p := ⟨g,by
    apply (Gamma1_mem ..).mpr
    change ((a : ℤ) : ZMod p) = 1 ∧ (d : ZMod p) = 1 ∧ ((m : ℤ) : ZMod p) = 0
    simpa only [Int.cast_natCast] using And.intro a1 (And.intro d1 m0)⟩
  let U := gammaOneTranslation p
  let π := (OggCES.CDT.Ihara.reduction m).comp (Gamma1 p).subtype
  have inv : (a : ZMod m)*(d : ZMod m) = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,zero_mul,add_zero] using
      congrArg (Int.cast (R:=ZMod m)) det
  have reduce : π (D*U) = π (U^(a^2)*D) := by
    ext i j
    change (((g.val*T.val) i j : ℤ) : ZMod m) = ((((T^(a^2)).val*g.val) i j : ℤ) : ZMod m)
    rw [← zpow_natCast,coe_T_zpow]
    change (((!![(a : ℤ),-b;(m : ℤ),d] * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)) i j : ℤ) : ZMod m) =
      (((!![1,((a^2:ℕ):ℤ);0,1] * (!![(a : ℤ),-b;(m : ℤ),d] : Matrix (Fin 2) (Fin 2) ℤ)) i j : ℤ) : ZMod m)
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -(a : ZMod m)*inv
  have mem : ((D*U)⁻¹*(U^(a^2)*D)).val ∈ Gamma m := by
    apply Gamma_mem'.mpr
    change π ((D*U)⁻¹*(U^(a^2)*D)) = 1
    rw [map_mul,map_inv,reduce,inv_mul_cancel]
  have e := period _ (TraceCongruence.gamma_anti (dvd_mul_left t p) mem)
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  rw [map_mul,map_mul,map_pow,mul_comm (χ D)] at e
  have equal := mul_right_cancel e
  let k := c*(2+p*c)
  have size : p*k+1=a^2 := by dsimp [k,a]; ring
  have annihilate : (χ U ^ p)^k=1 := by
    apply mul_right_cancel (b:=χ U)
    rw [← pow_mul,← pow_succ,size,one_mul]
    exact equal.symm
  have cp2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have cop : p.Coprime k := cp.mul_right ((Nat.coprime_add_mul_left_right p 2 c).mpr cp2)
  exact (pow_eq_one_iff_of_coprime cop).mp ⟨by rw [← pow_mul,← pow_two]; exact tors,annihilate⟩

private theorem order_integral_of_translation {z : tower} (nz : z ≠ 0) (fixed : modularSlash T z = z) :
    ∃ b : ℤ, z.val.order = b := by
  have law : modularSlash (T^(1:ℤ)) z = z := by simpa using fixed
  have eqn := congrArg (fun x : tower => x.val.coeff z.val.order) law
  rw [DyadicCharacter.slashT_coeff,_root_.zpow_one] at eqn
  have scalar := mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr (fun h => nz (Subtype.ext h)))
    (eqn.trans (one_mul _).symm)
  change Complex.exp (2*Real.pi*Complex.I*(z.val.order : ℂ)) = 1 at scalar
  obtain ⟨b,hb⟩ := Complex.exp_eq_one_iff.mp scalar
  have n : (2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have e := mul_left_cancel₀ n (hb.trans (mul_comm (b : ℂ) _))
  exact ⟨b,by exact_mod_cast e⟩

/-- Any p²-th root of an actual rational function in the congruence tower
forces p-divisibility of its geometric order at infinity. -/
theorem infinity_dvd_of_level_square_root {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (f : (x1FunctionField p)ˣ) (root : ∃ y : tower, y^(p^2) = (towerEmbedding p f.val).val) :
    (p : ℤ) ∣ (infinityPlace p).ord (rationalFunctionHom _ f.val) := by
  obtain ⟨z,eqn⟩ := root
  have nf : (towerEmbedding p f.val).val ≠ 0 :=
    (map_ne_zero ((slashFixed (Gamma1 p)).subtype.comp (towerEmbedding p))).mpr f.ne_zero
  have nz : z ≠ 0 := by
    rintro rfl
    exact nf (eqn.symm.trans (zero_pow (by positivity : p^2 ≠ 0)))
  let y := Units.mk0 z nz
  have fixed : y.val^(p^2) ∈ slashFixed (Gamma1 p) := eqn ▸ (towerEmbedding p f.val).property
  let χ := radicalCharacter (pow_pos (Fact.out : p.Prime).pos 2) y fixed
  obtain ⟨t,per⟩ := exists_principal_fixed z
  have period (g : Gamma1 p) (hg : g.val ∈ Gamma t) : χ g = 1 := by
    apply Units.ext
    change modularSlash g.val z / z = 1
    rw [per g.val hg,div_self nz]
  have hT : T ∈ Gamma1 p := (gammaOneTranslation p).property
  have tors : (χ (gammaOneTranslation p))^(p^2)=1 := by
    apply Units.ext
    change (modularSlash T z/z)^(p^2) = 1
    rw [div_pow,← map_pow,eqn,(towerEmbedding p f.val).property T hT,div_self nf]
  have kill := congrArg Units.val (translation_p_order large χ t.property period tors)
  change (modularSlash T z/z)^p = 1 at kill
  rw [div_pow,← map_pow,div_eq_one_iff_eq (pow_ne_zero _ nz)] at kill
  obtain ⟨b,hb⟩ := order_integral_of_translation (pow_ne_zero _ nz) kill
  refine ⟨b,?_⟩
  have power := congrArg (fun x : tower => x.val.order) eqn.symm
  rw [GoodHecke.tower_infinity_order _ _ f.ne_zero] at power
  change ((_ : ℤ) : ℚ) = (z.val^(p^2)).order at power
  rw [pow_two,pow_mul,HahnSeries.order_pow,nsmul_eq_mul] at power
  change (z.val^p).order = (b : ℚ) at hb
  rw [hb] at power
  exact_mod_cast power

end OggCES.J1.Fourier

