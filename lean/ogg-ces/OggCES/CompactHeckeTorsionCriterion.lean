import OggCES.RationalLevelInduction
import OggCES.InfinityOffAffine

/-! The compact Hecke divisibility criterion from the action on rational
boundary divisors and primary torsion classes. All quotients are taken in
the actual Weil group of the smooth proper normalization. -/

section
noncomputable section
namespace OggCES.J0.CompactHecke
open AlgebraicGeometry GlobalTate NormalizedCharts CompactWeil FourierDivisor IntegralFourier LargePrime
open scoped Nat
variable {N : ℕ} (hn : 0<N)
local notation "D" => Weil (model ℚ N hn.ne')
local notation "K" => field ℚ N hn.ne'

abbrev toClass := QuotientAddGroup.mk' (CompactWeil.principal ℚ N hn.ne').range
abbrev deg := degree (modelToConstants ℚ N hn.ne')
abbrev toOpen := restrict ℚ N hn.ne'

theorem principal_range : (RationalLevel.principal hn).range = (CompactWeil.principal ℚ N hn.ne').range := by
  rw [← CompactChart.fourierRange N hn.ne' ℚ]
  ext d
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨u,rfl⟩
    let e := (Units.mapEquiv (Degeneracy.fourierEquiv hn.ne').toMulEquiv).toAdditive
    obtain ⟨v,rfl⟩ := e.surjective u
    exact ⟨v,rfl⟩

theorem principal_open (f : Functions N) :
    toOpen hn (RationalLevel.principal hn f) = openDivisor hn.ne' f := by
  ext v
  exact (fourierPrincipal_finite ℚ N hn.ne' _ v).trans (openDivisor_apply hn.ne' f v).symm

theorem principal_deg (f : Functions N) : deg hn (RationalLevel.principal hn f)=0 :=
  principal_divisor_degree_zero ℚ N hn.ne' _

theorem lift_open_degree_zero (y : AffinePicard.Div (affineRing ℚ N hn.ne')) :
    ∃ d : D, toOpen hn d=y ∧ deg hn d=0 := by
  obtain ⟨d,rfl⟩ := restrict_surjective ℚ N hn.ne' y
  let s := sectionDegree ℚ N hn.ne' (deg hn d)
  refine ⟨d-s,?_,by simp [s,deg,degree_section]⟩
  have zero : toOpen hn s=0 := by
    ext v
    change (Finsupp.single (infinity ℚ N hn.ne') (deg hn d)) (finitePoint ℚ N hn.ne' v)=0
    apply Finsupp.single_eq_of_ne
    intro eqn
    exact infinity_outside ℚ N hn.ne' (by
      rw [← eqn]; exact (in_finite_chart_iff ℚ N hn.ne' _).mp ⟨v,rfl⟩)
  rw [map_sub,zero,sub_zero]

/-- Clearing the prime-to-ℓ part of the order of a rational divisor class
reduces divisibility to the action on its ℓ-primary component. -/
theorem divisibility_of_primary {ℓ r : ℕ} [pr : Fact ℓ.Prime] (hr : r.Prime)
    (T : D →+ D)
    (compat : ∀ f : Functions N, T (RationalLevel.principal hn f) =
      RationalLevel.principal hn (AffineHecke.onFunctions N r hn.ne' hr.ne_zero f))
    (cusptors : ∀ b : D, deg hn b=0 → toOpen hn b=0 → IsOfFinAddOrder (toClass hn b))
    (cusp : ∀ b : D, deg hn b=0 → toOpen hn b=0 → T b=(r+1) • b)
    (primary : ∀ (d : D) (k : ℕ), ℓ^k • toClass hn d=0 →
      toClass hn (T d)=(r+1) • toClass hn d)
    (f : Functions N) (hf : Allowed (openDivisor hn.ne') ℓ f) :
    ∃ (m : ℕ) (g : Functions N), ℓ.Coprime m ∧
      m • RationalLevel.principal hn (HeckeAtPrime.theta r (AffineHecke.onFunctions N r hn.ne' hr.ne_zero) f) =
      ℓ • RationalLevel.principal hn g := by
  obtain ⟨y,hy⟩ := hf
  obtain ⟨d,hd,degreeD⟩ := lift_open_degree_zero hn y
  let b := ℓ • d - RationalLevel.principal hn f
  have openB : toOpen hn b=0 := by simp [b,hd,principal_open,hy]
  have degB : deg hn b=0 := by simp [b,degreeD,principal_deg]
  have zero : toClass hn (RationalLevel.principal hn f)=0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [← principal_range hn]
    exact ⟨f,rfl⟩
  let P := toClass hn d
  have cls : toClass hn b=ℓ • P := by
    change toClass hn (ℓ • d-RationalLevel.principal hn f)=ℓ • toClass hn d
    rw [map_sub,map_nsmul,zero,sub_zero]
  obtain ⟨a,ha,kill⟩ := (cls ▸ cusptors b degB openB : IsOfFinAddOrder (ℓ • P)).exists_nsmul_eq_zero
  have tors : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨a*ℓ,mul_pos ha pr.out.pos,by simpa [mul_smul] using kill⟩
  let o := addOrderOf P
  let m := ordCompl[ℓ] o
  have cm : ℓ.Coprime m := Nat.coprime_ordCompl pr.out (addOrderOf_pos_iff.mpr tors).ne'
  have prim : ℓ^o.factorization ℓ • toClass hn (m • d)=0 := by
    rw [map_nsmul,← mul_smul,show ℓ^o.factorization ℓ * m=o from Nat.ordProj_mul_ordCompl_eq_self o ℓ]
    exact addOrderOf_nsmul_eq_zero P
  have fixed := primary (m • d) _ prim
  let θ := HeckeAtPrime.theta r T
  have range : m • θ d ∈ (RationalLevel.principal hn).range := by
    rw [principal_range]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change toClass hn (m • θ d)=0
    rw [← map_nsmul θ,HeckeAtPrime.theta_apply,map_sub,map_nsmul (toClass hn),fixed,sub_self]
  obtain ⟨g,hg⟩ := range
  have onB : θ b=0 := sub_eq_zero.mpr (cusp b degB openB)
  have factor : θ (RationalLevel.principal hn f)=ℓ • θ d := by
    rw [show b=ℓ • d-RationalLevel.principal hn f from rfl,map_sub,map_nsmul,sub_eq_zero] at onB
    exact onB.symm
  have commutes : RationalLevel.principal hn
      (HeckeAtPrime.theta r (AffineHecke.onFunctions N r hn.ne' hr.ne_zero) f) = θ (RationalLevel.principal hn f) := by
    simp only [θ,HeckeAtPrime.theta_apply,map_sub,map_nsmul,compat]
  exact ⟨m,g,cm,by rw [commutes,factor,smul_comm m ℓ,← hg]⟩

end OggCES.J0.CompactHecke
