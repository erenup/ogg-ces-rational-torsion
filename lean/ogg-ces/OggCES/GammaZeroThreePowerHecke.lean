import OggCES.GammaZeroThreePowerKummer
import OggCES.IntegralHeckeEulerRecurrence

/-! # Rational 3-power torsion Fourier coordinates at every good prime -/

noncomputable section
namespace OggCES.J0.RationalFourier
open ModularCurve AlgebraicCurve IntegralFourier UpstreamModular Weierstrass

variable (N : ℕ) [NeZero N] (a : ℕ)
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "m" => (3^a : ℕ)

set_option maxHeartbeats 600000 in
private theorem good_equation {r : ℕ} [Fact r.Prime] (f g : (jField N)ˣ) (c : ℚˣ)
    (prod : ∀ ζ : Cˣ, IsPrimitiveRoot (ζ:C) r →
      (∏ j ∈ Finset.range r, qTwist (ζ^j) (geometric N f.val : LaurentSeries C)) *
        qExpand C r (qExpand C r (geometric N f.val : LaurentSeries C)) =
      qExpand C r ((algebraMap ℚ E c.val *
        (geometric N f.val^(r+1)*geometric N g.val^m) : E) : LaurentSeries C)) :
    ∀ n>0, threePowerCoordinate N a (n*r-1) (.ofMul f) =
      threePowerCoordinate N a (n-1) (.ofMul f) := by
  let scalar := Units.map (algebraMap ℚ (jField N)).toMonoidHom c
  let h := scalar*(f^(r+1)*g^m)
  let ι := Units.map (jField N).subtype.toMonoidHom
  have value : geometric N h.val = algebraMap ℚ E c.val * (geometric N f.val^(r+1)*geometric N g.val^m) := by
    simp only [h,scalar,Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_map,map_mul,map_pow]
    exact congrArg (fun z => z*_) (DFunLike.congr_fun (Subsingleton.elim
      ((geometric N).comp (algebraMap ℚ (jField N))) (algebraMap ℚ E)) c.val)
  have norms := padic_hecke_of_fourier_product 3 r (ι f) (ι h) (by
    intro ζ hζ
    change qExpand C r (coeffEmb C (laurent h.val.val)) =
      (∏ j ∈ Finset.range r, qTwist (ζ^j) (coeffEmb C (laurent f.val.val))) *
        qExpand C r (qExpand C r (coeffEmb C (laurent f.val.val)))
    rw [← coe_geometric,value,← coe_geometric]
    exact (prod ζ hζ).symm)
  have form : Additive.ofMul h = .ofMul scalar + ((r+1) • .ofMul f + m • .ofMul g) := rfl
  let e (n : ℕ) := threePowerCoordinate N a (n-1) (.ofMul f)
  apply prime_power_hecke_recurrence Nat.prime_three (Fact.out : r.Prime) a e
  intro n pos
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have frac (j : ℕ) : integralExponent 3 N j (.ofMul h) =
      (r:ℤ_[3])*integralExponent 3 N ((j+1)*r-1) (.ofMul f) +
        (if r∣j+1 then integralExponent 3 N ((j+1)/r-1) (.ofMul f) else integralExponent 3 N j (.ofMul f)) :=
    (congrArg (fun z => EulerRoot.exponents (unitPart z).val j) norms).trans (integral_hecke_exponent r Fact.out _ j)
  have exactEq := congrArg (PadicInt.toZModPow (p:=3) a) (frac i)
  rw [map_add (PadicInt.toZModPow a),map_mul (PadicInt.toZModPow a),
    map_natCast (PadicInt.toZModPow a) r,apply_ite (PadicInt.toZModPow a)] at exactEq
  have linear : threePowerCoordinate N a i (.ofMul h) = (r+1) • threePowerCoordinate N a i (.ofMul f) := by
    have sc : threePowerCoordinate N a i (.ofMul scalar) = 0 :=
      (congrArg (PadicInt.toZModPow a) (integralExponent_scalar 3 N i c)).trans (map_zero _)
    rw [form,map_add (threePowerCoordinate N a i),map_add (threePowerCoordinate N a i),
      map_nsmul,map_nsmul,sc,zero_add,nsmul_eq_mul m,ZMod.natCast_self,zero_mul,add_zero]
  exact exactEq.symm.trans linear

set_option maxHeartbeats 900000 in
/-- For x killed by 3^a and every r prime to the level, its coordinate at
the factor 1−q^(nr) equals the coordinate at 1−q^n, including r=3. -/
theorem threePowerPattern_good (x : rationalThreePowerTorsion N a) (r : ℕ)
    (prime : r.Prime) (good : ¬r∣N) (n : ℕ) (positive : 0<n) :
    threePowerPattern N a x (n*r-1)=threePowerPattern N a x (n-1) := by
  let : Fact r.Prime := ⟨prime⟩
  have kill : m • x.val = 0 := x.property
  have killed : m • x.val.val = 0 := ((rationalJZero N).subtype.map_nsmul m x.val).symm.trans
    ((congrArg (rationalJZero N).subtype kill).trans (map_zero _))
  obtain ⟨D,rep,fixed,f,nf,orders,ops⟩ := exists_fourier_functions_of_primary_point N Nat.prime_three
    (by decide) x.val.val x.val.property a killed
  let u := Units.mk0 f nf
  have pres : PresentsThreePowerPoint N a x.val u :=
    ⟨D,rep,fixed,fun w => by
      change w.ord (geometric N f)=(m:ℤ)*D.val w
      simpa only [Finsupp.smul_apply,nsmul_eq_mul] using (orders w).symm⟩
  obtain ⟨g,ng,_,c,nc,prod⟩ := ops ⟨r,prime⟩ good
  rw [threePowerPattern_of_presentation N a x u pres (n*r-1),threePowerPattern_of_presentation N a x u pres (n-1)]
  exact good_equation N a u (Units.mk0 g ng) (Units.mk0 c nc) prod n positive

/-- All positive coordinates of a rational point of order dividing 3^a
are determined by the indices supported on the prime divisors of N. -/
theorem threePowerPattern_levelPart (x : rationalThreePowerTorsion N a) (n : ℕ) (positive : 0<n) :
    threePowerPattern N a x (n-1)=threePowerPattern N a x (levelPart N n-1) := by
  let e (k : ℕ) := threePowerPattern N a x (k-1)
  have remove (l : List ℕ) (hl : ∀ q∈l, q.Prime) (b : ℕ) (hb : 0<b) :
      e (b*l.prod) = e (b*(l.filter (·∣N)).prod) := by
    induction l generalizing b with
    | nil => simp
    | cons q tail ih =>
      have prime := hl q (List.mem_cons_self ..)
      have ht (s : ℕ) (mem : s∈tail) : s.Prime := hl s (List.mem_cons_of_mem q mem)
      by_cases div : q∣N
      · simpa [List.filter_cons,div,Nat.mul_assoc] using ih ht (b*q) (Nat.mul_pos hb prime.pos)
      · simp only [List.prod_cons,List.filter_cons,div,decide_false,Bool.false_eq_true,ite_false]
        rw [← Nat.mul_assoc,Nat.mul_right_comm b q]
        exact (threePowerPattern_good N a x q prime div _ (Nat.mul_pos hb (List.prod_pos (fun s hs => (ht s hs).pos)))).trans (ih ht b hb)
  simpa only [Nat.one_mul,Nat.prod_primeFactorsList positive.ne',levelPart,e] using
    remove n.primeFactorsList (fun _ mem => Nat.prime_of_mem_primeFactorsList mem) 1 (by decide)

end OggCES.J0.RationalFourier

