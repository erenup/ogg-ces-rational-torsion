import OggCES.CubicInertPrimeThreeUnit
import OggCES.CubicShallowThreeMask
import OggCES.CubicShallowDepletionInduction
import OggCES.CubicTwoInertDepletion

/-! # The cubic factorization at 3p for every inert prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits UpstreamModular
local notation "pat" => rationalFourierPattern 3

/-- If the lower curve has level divisible by three, the mask at three
removes the coarse elliptic obstruction for a supported function with
vanishing coefficients at multiples of three. -/
theorem inert_supported_three_mask {r M : ℕ} (pr : r.Prime) (res : r%3=2)
    (mp : 0<M) (co : r.Coprime M) (three : 3∣M) (low : OggCES.UnitFactorization (openDivisor mp.ne') 3)
    (f : Functions (r*M)) (allow : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → pat (r*M) f n=0) (mask : ∀ n, 3∣n → pat (r*M) f n=0) :
    Splits (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f := by
  let np := Nat.mul_pos pr.pos mp
  obtain ⟨v,_,inside,_,ev⟩ := supported_descent_at_inert_prime pr res mp co f allow support
  obtain ⟨z,⟨D,dz⟩,_,ez⟩ := mask_at_three mp three v inside
  have same : pat M z=pat M v := by
    funext n
    rw [ez]
    by_cases d : 3∣n
    · have eqn := (ev (n*r)).symm.trans (mask _ (dvd_mul_of_dvd_left d r))
      simpa only [if_pos d,patternB,if_pos (dvd_mul_left r n),Nat.mul_div_cancel _ pr.pos] using eqn.symm
    · rw [if_neg d]
  obtain ⟨u,hu,pu⟩ := (splits_iff_realized mp z ⟨D,dz⟩).mp (low z D dz)
  change openDivisor mp.ne' u=0 at hu
  change pat M u=pat M z at pu
  let δ := (Units.map (degeneracy pr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  apply (splits_iff_realized np f allow).mpr
  refine ⟨δ u,?_,funext fun n => ?_⟩
  · change openDivisor np.ne' ((Units.map (degeneracy pr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive u)=0
    rw [Degeneracy.pull_principal mp.ne' np.ne',hu,map_zero]
  · change pat (r*M) (δ u) n=pat (r*M) f n
    rw [pattern_of_dilation 3 pr.ne_zero (dvd_refl (r*M)) u (δ u) rfl n,pu,same,ev]

private theorem masked_base {p : ℕ} (pp : p.Prime) (res : p%3=2) {L : ℕ} (np : 0<L) (level : L=p*3)
    (f : Functions L) (allow : Allowed (openDivisor np.ne') 3 f) (mask : ∀ n, 3∣n → pat L f n=0) :
    Splits (openDivisor np.ne') 3 f := by
  subst L
  have ne : p≠3 := by omega
  have pc : (p:ZMod 3)=-1 := by rw [← ZMod.natCast_mod p 3,res]; decide
  have cop := (Nat.coprime_primes Nat.prime_three pp).mpr ne.symm
  have free := Nat.prime_three.coprime_iff_not_dvd.mp cop
  have depth : ¬9∣p*3 := by intro d; exact free (Nat.dvd_of_mul_dvd_mul_right Nat.prime_three.pos (show 3*3∣p*3 from d))
  have off := shallow_off_prime_gcd np depth pp ne (dvd_mul_right p 3) f allow
  let e := pat (p*3) f
  let E := pairPattern 1 3+pairPattern p (3*p)
  have unit : E∈realized np := by
    have transport {M N : ℕ} (mp : 0<M) (lp : 0<N) (eqn : M=N) (h : E∈realized mp) : E∈realized lp := by subst N; exact h
    exact transport (Nat.mul_pos Nat.prime_three.pos pp.pos) np (mul_comm 3 p) (inert_three_unit pp.pos pc)
  let a := (e 1/8).val
  obtain ⟨u,hu,pu⟩ := (realized np).nsmul_mem unit a
  change openDivisor np.ne' u=0 at hu
  change pat (p*3) u=a • E at pu
  have umask (n : ℕ) (d : 3∣n) : E n=0 := by
    have both : 3*p∣n ↔ p∣n := ⟨fun h => (dvd_mul_left p 3).trans h, fun h => cop.mul_dvd_of_dvd_of_dvd d h⟩
    change pairPattern 1 3 n+pairPattern p (3*p) n=0
    simp [pairPattern,indicator,d,both]
  have rem : Allowed (openDivisor np.ne') 3 (f-u) := by
    obtain ⟨D,eq⟩ := allow
    exact ⟨D,by rw [map_sub,hu,sub_zero,eq]⟩
  have zero (n : ℕ) (d : 3∣n) : pat (p*3) (f-u) n=0 := by
    rw [map_sub,Pi.sub_apply,mask n d,pu,Pi.smul_apply,umask n d,smul_zero,sub_zero]
  have sup (n : ℕ) (hn : 0<n) (no : ¬p∣n) : pat (p*3) (f-u) n=0 := by
    by_cases div : 3∣n
    · exact zero n div
    have gc := (Nat.coprime_mul_iff_right.mpr ⟨(pp.coprime_iff_not_dvd.mpr no).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr div).symm⟩).gcd_eq_one
    have coef := off n hn no
    rw [gc] at coef
    have hol : ¬3*p∣n := fun d => no ((dvd_mul_left p 3).trans d)
    rw [map_sub,Pi.sub_apply,coef,pu,Pi.smul_apply]
    change e 1-(e 1/8).val • (pairPattern 1 3 n+pairPattern p (3*p) n)=0
    simp [nsmul_eq_mul,pairPattern,indicator,no,div,hol,show (8:ZMod 3)≠0 by decide]
  have fac := inert_supported_three_mask pp res Nat.prime_three.pos cop.symm (dvd_refl _)
    (unit_factorization_genus_zero (N:=3) (by decide) 3) (f-u) rem sup zero
  simpa only [sub_add_cancel] using splits_add fac (splits_unit hu)

/-- The shallow 3-primary input at level 3p, with no restriction on the
size of the prime p congruent to two modulo three. -/
theorem cubic_factorization_three_inert_prime {p : ℕ} (pp : p.Prime) (res : p%3=2) :
    OggCES.UnitFactorization (openDivisor (N:=3*p) (Nat.mul_pos Nat.prime_three.pos pp.pos).ne') 3 := by
  intro f D hd
  have ne : p≠3 := by omega
  have base {L : ℕ} (lp : 0<L) (eqn : L=p^1) : OggCES.UnitFactorization (openDivisor lp.ne') 3 := by
    subst L
    exact prime_power_three_factorization pp 1
  change Splits _ 3 f
  apply split_from_ternary_mask pp.pos (Nat.prime_three.coprime_iff_not_dvd.mp ((Nat.coprime_primes Nat.prime_three pp).mpr ne.symm))
    (base pp.pos (pow_one p).symm) f ⟨D,hd⟩
  exact masked_base pp res (Nat.mul_pos Nat.prime_three.pos pp.pos) (mul_comm 3 p)

end OggCES.J0.CubicDescent

