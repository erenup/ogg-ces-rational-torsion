import OggCES.CompactHeckeReduction

/-! The good Hecke eigenvalue on principal cusp divisors is unconditional.
Clearing a finite boundary class then gives the same equality on its
divisor representative. -/

section
noncomputable section
namespace OggCES.J0.CompactHecke
open Function UpperHalfPlane ModularForm CongruenceSubgroup RationalUnit IntegralFourier FourierDivisor PadicDisc
  LargePrime CompactWeil NormalizedCharts GlobalTate
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1000000

private theorem int_zero_of_prime_cast (a : ℤ) (van : ∀ p : ℕ, p.Prime → (a : ZMod p)=0) : a=0 := by
  by_contra ha
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (a.natAbs+1)
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (van p hp)
  have h : p ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr dvd
  have small := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h
  omega

variable {N : ℕ} (hn : 0<N)

theorem principal_zero_of_all_patterns (f : Functions N) (hf : openDivisor hn.ne' f=0)
    (zero : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0<n → rationalFourierPattern p N f n=0) :
    RationalLevel.principal hn f=0 := by
  obtain ⟨H,rep,hol,nv,inv,cusps⟩ := (analyticUnits 2 hn).unitValue f hf
  obtain ⟨y,orders⟩ := cusps hn
  obtain ⟨m,hm,all⟩ := modularUnit_degree_and_eta_power N hn
  obtain ⟨_,a,c,_,hc,eta⟩ := all H y hol nv inv orders
  let r := fun d ↦ 24*a d
  let b := ∑ d ∈ N.divisors, (d:ℤ)*a d
  have hb : ∑ d ∈ N.divisors, (d:ℤ)*r d=24*b := by
    simp only [b,r,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨u,h1,hu⟩ := normalizedEtaProduct_qExpansion_integral N r b hb
  have form : (fun z : ℍ ↦ (H^m) z / (c*(Periodic.qParam 1 z)^b))=normalizedEtaProduct N r b := by
    funext z
    change H z ^ m / _ = _
    rw [eta z]
    exact mul_div_mul_left _ _ hc
  have an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ (H^m) z/(c*(Periodic.qParam 1 z)^b))) 0 := by
    rw [form]; exact analyticAt_normalizedEtaProduct N r b hb
  have expansion : qExpansion 1 (fun z : ℍ ↦ (H^m) z/(c*(Periodic.qParam 1 z)^b))=u.val.map (Int.castRingHom ℂ) := by rw [form,hu]
  have eu (n : ℕ) (pos : 0<n) : etaExponent N r n=0 := by
    apply int_zero_of_prime_cast
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    have comp := (fourierComparison p hn).laurent _ _ (RepresentsFourier.power rep m) c b u hc h1 an expansion
    have pat := Weierstrass.unitPart_of_laurent b u h1 comp
    have ep := padic_pattern_of_eta_qExpansion p u.val hu (fun z ↦ by
      rw [normalizedEtaProduct,etaProduct_eq_leading_mul_unit N r b hb z]
      exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))) n pos
    rw [← ep,← pat]
    change rationalFourierPattern p N (m • f) n=0
    rw [map_nsmul,Pi.smul_apply,zero p n pos,smul_zero]
  have ar := eq_zero_on_divisors_of_etaExponent_eq_zero N hn r eu
  have az (d : ℕ) (hd : d∈N.divisors) : a d=0 := (mul_eq_zero.mp (ar d hd)).resolve_left (by decide)
  have bz : b=0 := Finset.sum_eq_zero fun d hd ↦ by rw [az d hd,mul_zero]
  have val : normalizedEtaProduct N r b=1 := by
    funext z
    have rone : etaProduct N r z=1 := Finset.prod_eq_one fun d hd ↦ by rw [ar d hd,zpow_zero]
    simp [normalizedEtaProduct,rone,bz]
  have uone : u.val=1 := PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective (by
    rw [← hu,val,qExpansion_one,map_one])
  obtain ⟨d,_,fd⟩ := (RepresentsFourier.power rep m).leading_constant c b u hc an expansion
  have eqn : (m • f).toMul.val=(d : jField N) := by
    apply Subtype.ext
    simpa [bz,uone,integralFraction] using fd
  have zer : RationalLevel.principal hn (m • f)=0 := by
    let v := Units.map (functionHom hn.ne').toMonoidHom (m • f).toMul
    apply (fourierPrincipal_kernel ℚ N hn.ne' v).mpr
    refine ⟨d,?_⟩
    change (functionHom hn.ne') (m • f).toMul.val = _
    rw [eqn,map_ratCast]
    simp
  rw [map_nsmul] at zer
  ext P
  have ev := DFunLike.congr_fun zer P
  change m • ((RationalLevel.principal hn f) P)=0 at ev
  rw [nsmul_eq_mul] at ev
  exact (mul_eq_zero.mp ev).resolve_left (by exact_mod_cast hm.ne')

variable {r : ℕ} (hr : r.Prime) (good : ¬r∣N)

include good in
theorem theta_pattern_unit (f : Functions N) (hf : openDivisor hn.ne' f=0)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (pos : 0<n) :
    rationalFourierPattern p N (HeckeAtPrime.theta r (AffineHecke.onFunctions N r hn.ne' hr.ne_zero) f) n=0 := by
  let : Fact r.Prime := ⟨hr⟩
  let : NeZero N := ⟨hn.ne'⟩
  let E := rationalFourierPattern p N f
  have cop := hr.coprime_iff_not_dvd.mpr good
  have scale (k : ℕ) (hk : 0<k) : E (k*r)=E k := by
    have shape (t : ℕ) (ht : 0<t) : E t=E (t.gcd N) := (analyticUnits p hn).shape hn f hf t ht
    exact (shape _ (mul_pos hk hr.pos)).trans ((congrArg E (cop.gcd_mul_right_cancel k)).trans (shape k hk).symm)
  have acts := congrFun (GoodFourier.pattern_hecke (p:=p) hn cop f) n
  rw [HeckeAtPrime.theta_apply,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,sub_eq_zero]
  change rationalFourierPattern p N (AffineHecke.onFunctions N r hn.ne' hr.ne_zero f) n=(r+1) • E n
  rw [acts]
  change (r:ZMod p) * E (n*r) + (if r∣n then 0 else E n) + (if r∣n then E (n/r) else 0) = _
  rw [scale n pos,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  by_cases hd : r∣n
  · have divpos := Nat.div_pos (Nat.le_of_dvd pos hd) hr.pos
    have divided := scale (n/r) divpos
    rw [Nat.div_mul_cancel hd] at divided
    simp [hd,divided]
  · simp [hd]

include good in
theorem principal_boundary_eigenvalue (f : Functions N) (hf : openDivisor hn.ne' f=0) :
    onDivisors hn.ne' hr.ne_zero (RationalLevel.principal hn f)=(r+1) • RationalLevel.principal hn f := by
  let θ := HeckeAtPrime.theta r (AffineHecke.onFunctions N r hn.ne' hr.ne_zero)
  have van : openDivisor hn.ne' (θ f)=0 := by
    rw [show θ f=AffineHecke.onFunctions N r hn.ne' hr.ne_zero f - (r+1) • f from rfl,
      map_sub,map_nsmul,AffineHecke.principal_correspondence,hf,map_zero,smul_zero,sub_zero]
  have z := principal_zero_of_all_patterns hn (θ f) van (theta_pattern_unit hn hr good f hf)
  change RationalLevel.principal hn (AffineHecke.onFunctions N r hn.ne' hr.ne_zero f - (r+1) • f)=0 at z
  rw [map_sub,map_nsmul,sub_eq_zero,← principal_correspondence] at z
  exact z

include good in
theorem boundary_eigenvalue_of_torsion (b : Weil (model ℚ N hn.ne'))
    (openB : toOpen hn b=0) (tors : IsOfFinAddOrder (toClass hn b)) :
    onDivisors hn.ne' hr.ne_zero b=(r+1) • b := by
  obtain ⟨m,pos,kill⟩ := tors.exists_nsmul_eq_zero
  have mem : m • b ∈ (RationalLevel.principal hn).range := by
    rw [principal_range]
    exact (QuotientAddGroup.eq_zero_iff _).mp (show toClass hn (m • b)=0 from (map_nsmul (toClass hn) m b).trans kill)
  obtain ⟨f,eqn⟩ := mem
  have ofn : openDivisor hn.ne' f=0 := by rw [← principal_open hn f,eqn,map_nsmul,openB,smul_zero]
  have h := principal_boundary_eigenvalue hn hr good f ofn
  rw [eqn,map_nsmul,smul_comm (r+1) m] at h
  ext P
  have eq := DFunLike.congr_fun h P
  simp only [Finsupp.smul_apply,nsmul_eq_mul] at eq ⊢
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne' : (m:ℤ)≠0) eq

theorem goodHeckeDivisibility_of_torsion {ℓ : ℕ} [Fact ℓ.Prime]
    (cusptors : ∀ {L} (hL : 0<L) (b : Weil (model ℚ L hL.ne')),
      deg hL b=0 → toOpen hL b=0 → IsOfFinAddOrder (toClass hL b))
    (primary : ∀ {L q} (hL : 0<L) (hq : q.Prime), ¬q∣L → ∀ (d : Weil (model ℚ L hL.ne')) (k : ℕ),
      ℓ^k • toClass hL d=0 → classOp hL hq.ne_zero (toClass hL d)=(q+1) • toClass hL d) :
    RationalLevel.GoodHeckeDivisibility ℓ :=
  goodHeckeDivisibility_of_boundary_and_primary cusptors
    (fun hL hq good b degB openB ↦ boundary_eigenvalue_of_torsion hL hq good b openB (cusptors hL b degB openB))
    primary

end OggCES.J0.CompactHecke
