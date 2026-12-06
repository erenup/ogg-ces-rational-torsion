import OggCES.GammaZeroThreePowerDescent
import OggCES.GammaZeroTernaryKummerPattern

/-! # Integral Fourier detection of rational 3-power torsion on X₀(N) -/

noncomputable section
namespace OggCES.J0.RationalFourier
open AlgebraicCurve ModularCurve IntegralFourier UpstreamModular

variable (N : ℕ) [NeZero N] (a : ℕ)
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "F₀" => modularFunctionFieldFull N
local notation "J" => rationalJZero N
local notation "m" => (3^a : ℕ)

/-- The full subgroup killed by the specified power of three. -/
def rationalThreePowerTorsion : AddSubgroup J := (m • AddMonoidHom.id J).ker

/-- The divisor of the rational radicand is 3^a times a fixed divisor
representing x on the compact geometric curve. -/
def PresentsThreePowerPoint (x : J) (u : (jField N)ˣ) : Prop :=
  ∃ D : Divisor.degZero (K:=C) (F:=↥E), Pic0.mk D=x.val ∧
    (∀ σ : Gal(C/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
    ∀ v : Place C E, v.ord (geometric N u.val)=(m:ℤ)*D.val v

private theorem power_presentation (x : rationalThreePowerTorsion N a) :
    ∃ u : (jField N)ˣ, PresentsThreePowerPoint N a x.val u := by
  have kill : m • x.val = 0 := x.property
  have fin : m • x.val.val = 0 := ((rationalJZero N).subtype.map_nsmul m x.val).symm.trans
    ((congrArg (rationalJZero N).subtype kill).trans (map_zero _))
  obtain ⟨D,dx,df,u,ord,_,_⟩ := exists_primary_fourier_open_orders N (ℓ:=3) (by decide) x.val.val x.val.property a fin
  exact ⟨u,D,dx,df,fun v => by simpa only [Finsupp.smul_apply,nsmul_eq_mul] using (ord v).symm⟩

theorem PresentsThreePowerPoint.mul {x y : J} {u v : (jField N)ˣ}
    (hu : PresentsThreePowerPoint N a x u) (hv : PresentsThreePowerPoint N a y v) :
    PresentsThreePowerPoint N a (x+y) (u*v) := by
  obtain ⟨D,dx,df,du⟩ := hu
  obtain ⟨B,bx,bf,bv⟩ := hv
  refine ⟨D+B,?_,?_,?_⟩
  · change (QuotientAddGroup.mk' _) (D+B) = x.val+y.val
    rw [map_add,show (QuotientAddGroup.mk' _) D = x.val from dx,show (QuotientAddGroup.mk' _) B = y.val from bx]
  · intro σ
    change _ • (D.val+B.val)=D.val+B.val
    rw [smul_add,df,bf]
  · intro w
    change w.ord (geometric N (u.val*v.val)) = (m:ℤ)*(D.val w+B.val w)
    rw [map_mul,w.ord_mul ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr v.ne_zero),du,bv,mul_add]

/-- Reduction of a single normalized p-adic coordinate at precision 3^a. -/
def threePowerCoordinate (i : ℕ) : Functions N →+ ZMod m :=
  (PadicInt.toZModPow (p:=3) a).toAddMonoidHom.comp (integralExponent 3 N i)

theorem PresentsThreePowerPoint.coordinate_eq {x : J} {u v : (jField N)ˣ}
    (hu : PresentsThreePowerPoint N a x u) (hv : PresentsThreePowerPoint N a x v) (i : ℕ) :
    threePowerCoordinate N a i (.ofMul u) = threePowerCoordinate N a i (.ofMul v) := by
  obtain ⟨D,dx,df,du⟩ := hu
  obtain ⟨B,bx,bf,bv⟩ := hv
  let ι := fieldEquiv N
  obtain ⟨c,h,_,eqn⟩ := rational_twist_of_equivalent_geometric_divisors N D B df bf (dx.trans bx.symm) m
    (Units.map ι.toMonoidHom u) (Units.map ι.toMonoidHom v) du bv
  let c' := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)
  let h' := Additive.ofMul (Units.map ι.symm.toMonoidHom h)
  have fac : Additive.ofMul u = c' + (Additive.ofMul v + m • h') := by
    apply Additive.toMul.injective
    apply Units.ext
    apply ι.injective
    change ι u.val = ι ((c.val : jField N)*(v.val*(ι.symm h.val)^m))
    rw [map_mul,map_mul,map_pow,ι.apply_symm_apply,map_ratCast]
    exact eqn
  have scalar : threePowerCoordinate N a i c' = 0 := by
    change PadicInt.toZModPow a (integralExponent 3 N i c') = 0
    rw [show integralExponent 3 N i c' = 0 from integralExponent_scalar 3 N i c,map_zero]
  rw [fac,map_add,map_add,map_nsmul,scalar,zero_add,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero]

private def powerUnit (x : rationalThreePowerTorsion N a) : (jField N)ˣ := (power_presentation N a x).choose

private theorem powerUnit_spec (x : rationalThreePowerTorsion N a) :
    PresentsThreePowerPoint N a x.val (powerUnit N a x) := (power_presentation N a x).choose_spec

private def powerCoordinates : Functions N →+ (ℕ → ZMod m) :=
  AddMonoidHom.pi (fun i => threePowerCoordinate N a i)

private theorem coordinates_equal {x : J} {u v : (jField N)ˣ}
    (hu : PresentsThreePowerPoint N a x u) (hv : PresentsThreePowerPoint N a x v) :
    powerCoordinates N a (.ofMul u)=powerCoordinates N a (.ofMul v) :=
  funext (PresentsThreePowerPoint.coordinate_eq N a hu hv)

omit [NeZero N] in
private theorem coordinates_mul (u v : (jField N)ˣ) :
    powerCoordinates N a (.ofMul (u*v)) = powerCoordinates N a (.ofMul u) + powerCoordinates N a (.ofMul v) := by
  have sum : Additive.ofMul u + Additive.ofMul v = Additive.ofMul (u*v) := rfl
  have eqn := (powerCoordinates N a).map_add (Additive.ofMul u) (Additive.ofMul v)
  rw [sum] at eqn
  exact eqn

/-- The homomorphism sends a rational point killed by 3^a to the Euler
exponents of any presenting function, indexed by the factors 1−q^(i+1). -/
def threePowerPattern : rationalThreePowerTorsion N a →+ (ℕ → ZMod m) :=
  AddMonoidHom.mk' (fun x => powerCoordinates N a (.ofMul (powerUnit N a x))) (by
    intro x y
    have choose : PresentsThreePowerPoint N a (x+y).val (powerUnit N a x * powerUnit N a y) :=
      PresentsThreePowerPoint.mul N a (powerUnit_spec N a x) (powerUnit_spec N a y)
    rw [coordinates_equal N a (powerUnit_spec N a (x+y)) choose]
    exact coordinates_mul N a (powerUnit N a x) (powerUnit N a y))

theorem threePowerPattern_of_presentation (x : rationalThreePowerTorsion N a) (u : (jField N)ˣ)
    (hu : PresentsThreePowerPoint N a x.val u) (i : ℕ) :
    threePowerPattern N a x i = threePowerCoordinate N a i (.ofMul u) :=
  PresentsThreePowerPoint.coordinate_eq N a (power_presentation N a x).choose_spec hu i

/-- The full set of Fourier residues modulo 3^a detects every rational point
of J₀(N) killed by 3^a, at all positive levels. -/
theorem threePowerPattern_injective : Function.Injective (threePowerPattern N a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x zero
  obtain ⟨D,rep,_,ord⟩ := powerUnit_spec N a x
  obtain ⟨h,nh,principal⟩ := principal_of_three_power_exponents N a D.val (powerUnit N a x)
    (fun v => by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ord v)
    (fun i => (exponent_residue_zero_iff 3 a _).mp (congrFun zero i))
  have cls : Pic0.mk D = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨geometric N h,(map_ne_zero _).mpr nh,principal⟩
  exact Subtype.ext (Subtype.ext (rep.symm.trans cls))

end OggCES.J0.RationalFourier

