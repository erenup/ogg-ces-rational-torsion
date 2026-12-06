module

public import OggCES.CDTIharaFaithful
public import OggCES.TraceCongruence
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.RingTheory.Coprime.Lemmas

/-! The Wohlfahrt level criterion in SL₂(ℤ), by descent in the principal
congruence level. The tangent step works even at the primes dividing the width. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open OggCES.J0 Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

private theorem entry_criterion (n : ℕ) (g : SL(2,ℤ)) : g ∈ Gamma n ↔
    (n:ℤ) ∣ g 0 0 - 1 ∧ (n:ℤ) ∣ g 0 1 ∧ (n:ℤ) ∣ g 1 0 ∧ (n:ℤ) ∣ g 1 1 - 1 := by
  rw [Gamma_mem]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]

theorem principal_inf_coprime {n p : ℕ} (h : n.Coprime p) : Gamma n ⊓ Gamma p = Gamma (n*p) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨a,b,c,d⟩ := (entry_criterion n g).mp hg.1
    obtain ⟨e,f,i,j⟩ := (entry_criterion p g).mp hg.2
    apply (entry_criterion _ _).mpr
    push_cast
    have cop : IsCoprime (n:ℤ) (p:ℤ) := Nat.isCoprime_iff_coprime.mpr h
    exact ⟨cop.mul_dvd a e, cop.mul_dvd b f, cop.mul_dvd c i, cop.mul_dvd d j⟩
  · exact le_inf (TraceCongruence.gamma_anti (dvd_mul_right ..)) (TraceCongruence.gamma_anti (dvd_mul_left ..))

private def upper (x : ℤ) : SL(2,ℤ) := T^x
private def lower (x : ℤ) : SL(2,ℤ) := S * T^(-x) * S⁻¹

private theorem upper_entries (x : ℤ) : (upper x).val = !![1,x;0,1] := coe_T_zpow x
private theorem lower_entries (x : ℤ) : (lower x).val = !![1,0;x,1] := by
  simp only [lower,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.SL2_inv_expl,coe_S,coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private theorem conj_width {H : Subgroup SL(2,ℤ)} {n : ℕ} (width : cuspWidth H ∣ n)
    (g : SL(2,ℤ)) (v : ℤ) : g * upper ((n:ℤ)*v) * g⁻¹ ∈ H := by
  have hx := (width_dvd_iff H n).mp width g
  have eqn : g * upper ((n:ℤ)*v) * g⁻¹ = (g*T^n*g⁻¹)^v := by
    change MulAut.conj g (T^((n:ℤ)*v)) = (MulAut.conj g (T^n))^v
    rw [_root_.zpow_mul,zpow_natCast,map_zpow]
  exact eqn ▸ H.zpow_mem hx v

private theorem lift_equal {H : Subgroup SL(2,ℤ)} {m : ℕ} (inc : Gamma m ≤ H)
    {a g : SL(2,ℤ)} (ha : a ∈ H) (e : Ihara.reduction m a = Ihara.reduction m g) : g ∈ H := by
  have diff : a⁻¹*g ∈ Gamma m := Gamma_mem'.mpr (by change Ihara.reduction m (a⁻¹*g) = 1; rw [map_mul,map_inv,e,inv_mul_cancel])
  simpa using H.mul_mem ha (inc diff)

private theorem tangent {R : Type*} [CommRing R] (t a b c : R) (nil : t^2 = 0) :
    !![1+t*a,-(t*a); t*a,1-t*a] * !![1,t*(b+a);0,1] * !![1,0;t*(c-a),1] =
    !![1+t*a,t*b; t*c,1-t*a] := by
  have cube : t^3 = 0 := by rw [pow_succ,nil,zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp_all

/-- The width-n parabolics generate the whole first congruence layer Γ(n)/Γ(n²),
including the diagonal direction in the trace-zero matrices modulo n. -/
theorem principal_square_lift {H : Subgroup SL(2,ℤ)} {n : ℕ} (width : cuspWidth H ∣ n)
    (inc : Gamma (n^2) ≤ H) : Gamma n ≤ H := by
  intro g hg
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := (entry_criterion n g).mp hg
  have haa : g 0 0 = 1+(n:ℤ)*a := by linarith
  have hdd : g 1 1 = 1+(n:ℤ)*d := by linarith
  let v := lower 1
  let x := v * upper ((n:ℤ)*(-a)) * v⁻¹
  let y := upper ((n:ℤ)*(b+a))
  let z := lower ((n:ℤ)*(c-a))
  have hx : x ∈ H := conj_width width v (-a)
  have hy : y ∈ H := by simpa only [one_mul,inv_one,mul_one,y] using conj_width width 1 (b+a)
  have hz : z ∈ H := by simpa only [z,lower,upper,mul_neg] using conj_width width S (-(c-a))
  apply lift_equal inc (H.mul_mem (H.mul_mem hx hy) hz)
  let R := ZMod (n^2)
  let ε : R := n
  have nil : ε^2 = 0 := by change (n:ZMod (n^2))^2 = 0; rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have trace : 1+(ε:R)*d = 1-ε*a := by
    have det := g.property
    rw [Matrix.det_fin_two,haa,hb,hc,hdd] at det
    have e := congrArg (Int.cast (R := R)) det
    push_cast at e
    change (1+ε*a)*(1+ε*d) - ε*b*(ε*c) = 1 at e
    linear_combination e - ((a: R)*d-(b:R)*c)*nil
  have vx : (Ihara.reduction (n^2) x).val = !![1+ε*a,-(ε*a); ε*a,1-ε*a] := by
    change ((v.val * (upper _).val * (v⁻¹).val).map (Int.castRingHom R)) = _
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl,upper_entries]
    change ((v.val * _ * !![v 1 1,-v 0 1; -v 1 0,v 0 0]).map (Int.castRingHom R)) = _
    rw [show v.val = _ from lower_entries 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε,R]
    ring
  have vy : (Ihara.reduction (n^2) y).val = !![1,ε*(b+a);0,1] := by
    change ((upper _).val.map (Int.castRingHom R)) = _
    rw [upper_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε,R]
  have vz : (Ihara.reduction (n^2) z).val = !![1,0;ε*(c-a),1] := by
    change ((lower _).val.map (Int.castRingHom R)) = _
    rw [lower_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε,R]
  have vg : (Ihara.reduction (n^2) g).val = !![1+ε*a,ε*b; ε*c,1-ε*a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [haa,hb,hc,hdd,← trace,ε,R]
  rw [map_mul,map_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,vx,vy,vz,vg]
  exact tangent ε (a:R) b c nil

/-- Remove a single prime factor from a principal congruence level using the
width. Both branches allow arbitrary positive or zero n. -/
theorem prime_level_lift {H : Subgroup SL(2,ℤ)} {n p : ℕ} (prime : p.Prime)
    (width : cuspWidth H ∣ n) (inc : Gamma (n*p) ≤ H) : Gamma n ≤ H := by
  by_cases hp : p ∣ n
  · apply principal_square_lift width
    exact (TraceCongruence.gamma_anti (by simpa only [pow_two] using Nat.mul_dvd_mul_left n hp)).trans inc
  · let _ : Fact p.Prime := ⟨prime⟩
    let K := H ⊓ Gamma n
    have wK : cuspWidth K ∣ n := by
      rw [show K = H ⊓ Gamma n from rfl, width_inf, width_principal]
      exact Nat.lcm_dvd width dvd_rfl
    have sur := Ihara.reduction_eq_top hp K wK
    intro g hg
    obtain ⟨h,hh,e⟩ : Ihara.reduction p g ∈ K.map (Ihara.reduction p) := sur ▸ Subgroup.mem_top _
    have d : h⁻¹*g ∈ Gamma (n*p) := by
      rw [← principal_inf_coprime (prime.coprime_iff_not_dvd.mpr hp).symm]
      refine ⟨(Gamma n).mul_mem ((Gamma n).inv_mem hh.2) hg,Gamma_mem'.mpr ?_⟩
      change Ihara.reduction p (h⁻¹*g) = 1
      rw [map_mul,map_inv,e,inv_mul_cancel]
    simpa using H.mul_mem hh.1 (inc d)

/-- A congruence subgroup containing a common period n at every cusp contains
Γ(n). No normality of the subgroup or parity condition on n is required. -/
theorem wohlfahrt_criterion (H : Subgroup SL(2,ℤ)) {m n : ℕ} (hm : 0 < m)
    (congruence : Gamma m ≤ H) (width : cuspWidth H ∣ n) : Gamma n ≤ H := by
  have descent (k : ℕ) : 0 < k → Gamma (n*k) ≤ H → Gamma n ≤ H := by
    induction k using induction_on_primes with
    | zero => omega
    | one => simp
    | prime_mul p k prime ih =>
      intro pos levels
      apply ih (Nat.pos_of_mul_pos_left pos)
      apply prime_level_lift prime (dvd_trans width (dvd_mul_right n k))
      simpa only [Nat.mul_assoc,mul_comm p k] using levels
  exact descent m hm ((TraceCongruence.gamma_anti (dvd_mul_left m n)).trans congruence)

/-- The classical congruence level of a congruence subgroup is exactly its
common cusp width, expressed as a divisibility criterion for all levels. -/
theorem principal_le_iff_width_dvd (H : Subgroup SL(2,ℤ)) {m : ℕ} (hm : 0 < m)
    (congruence : Gamma m ≤ H) (n : ℕ) : Gamma n ≤ H ↔ cuspWidth H ∣ n := by
  constructor
  · intro h
    simpa only [width_principal] using width_anti h
  · exact wohlfahrt_criterion H hm congruence

namespace Ihara
open Monoid

/-- Failure of CDT's paired monodromy produces a nontrivial quotient of the
actual S-arithmetic principal congruence group whose kernel contains no
principal congruence group of level prime to p. For finite Q this is a finite
noncongruence quotient, exactly the obstruction ruled out by Mennicke–Serre. -/
theorem arithmetic_noncongruence_obstruction {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (failure : ¬ Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true)))) :
    ∃ (D : Subgroup Q) (_ : D.Normal), Nontrivial (Q ⧸ D) ∧
      ∃ (φ : (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker →* Q ⧸ D),
        Function.Surjective φ ∧ ∀ {m : ℕ}, 0 < m → ∀ cop : p.Coprime m,
          ∃ g, arithmeticReduction cop g.val = 1 ∧ φ g ≠ 1 := by
  obtain ⟨D,normal,ntr,π,φ,hs,legs⟩ := arithmetic_obstruction hp hH hn f hf hk failure
  let ψ := (π false).comp f
  let K := ψ.ker.map (Gamma N).subtype
  have hHK : H ≤ K := by
    intro x hx
    exact ⟨⟨x,hH hx⟩, by change π false (f _) = 1; rw [hk ⟨x,hx⟩,map_one],rfl⟩
  refine ⟨D,normal,ntr,φ,hs,?_⟩
  intro m mpos cop
  by_contra! empty
  have Npos : 0 < N := Nat.pos_of_ne_zero fun z ↦ hp (z ▸ dvd_zero _)
  have cond : Gamma (N*m) ≤ K := by
    intro a ha
    let g : Gamma N := ⟨a,TraceCongruence.gamma_anti (dvd_mul_right N m) ha⟩
    have gm := TraceCongruence.gamma_anti (dvd_mul_left m N) ha
    let w : amalgam N p := PushoutI.of false g
    let b := arithmeticAmalgamEquiv hp w
    have val : b.val = arithmeticVertex N p false g :=
      DFunLike.congr_fun (arithmeticRealization_vertex N p (Fact.out : p.Prime).ne_zero false) g
    have red : arithmeticReduction cop b.val = reduction m a := by
      rw [val]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change reduceAway cop (a i j : localized p) = (a i j : ZMod m)
      exact map_intCast _ _
    have he : φ b = 1 := empty b (red.trans (Gamma_mem'.mp gm))
    have restrict : φ b = ψ g := DFunLike.congr_fun (legs false).2 g
    exact ⟨g,restrict.symm.trans he,rfl⟩
  have all := wohlfahrt_criterion K (Nat.mul_pos Npos mpos) cond ((width_anti hHK).trans hn)
  have trivial (g : Gamma N) : ψ g = 1 := by
    obtain ⟨a,ha,eqn⟩ := all g.property
    exact (congrArg ψ (Subtype.ext eqn : a = g)).symm.trans ha
  obtain ⟨y,hy⟩ := exists_ne (1 : Q ⧸ D)
  obtain ⟨g,eqn⟩ := (legs false).1.comp hf y
  exact hy (eqn ▸ trivial g)

end Ihara

end OggCES.CDT
