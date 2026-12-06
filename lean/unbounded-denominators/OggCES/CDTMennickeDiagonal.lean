module

public import OggCES.CDTMennickePrimes
public import OggCES.CDTMennickeElementary

/-! Diagonal centralization of the principal subgroup in the relative
elementary quotient of SL₂(ℤ[1/p]), via signed Dirichlet primes. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Mennicke
open Matrix CongruenceSubgroup OggCES.CDT.Ihara
open scoped MatrixGroups

private theorem commute_of_prime_avoidance {Q : Type*} [Group Q] (a b : Q)
    (test : ∀ ℓ : ℕ, ℓ.Prime → ∃ k : ℕ, ¬ ℓ ∣ k ∧ Commute (a^k) b) : Commute a b := by
  let c := ConjAct.toConjAct a
  have conv (k : ℕ) : c^k • b = b ↔ Commute (a^k) b := by
    change (a^k * b * (a^k)⁻¹ = b) ↔ a^k*b=b*a^k
    exact mul_inv_eq_iff_eq_mul
  have min : MulAction.period c b = 1 := by
    by_contra hn
    obtain ⟨ℓ,pr,d⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨k,no,yes⟩ := test ℓ pr
    exact no (dvd_trans d (MulAction.pow_smul_eq_iff_period_dvd.mp ((conv k).mpr yes)))
  simpa using (conv 1).mp (MulAction.pow_smul_eq_iff_period_dvd.mpr (min ▸ dvd_refl _))

private theorem vertex0 {p m : ℕ} (i : Bool) (g : Gamma m) :
    arithmeticVertex m p i g 0 0 = (g.val 0 0:localized p) := by cases i <;> rfl

private theorem vertex1 {p m : ℕ} (i : Bool) (g : Gamma m) :
    ∃ u : (localized p)ˣ, arithmeticVertex m p i g 0 1 = (u:localized p)*(g.val 0 1:localized p) := by
  cases i with
  | false => exact ⟨1,(one_mul _).symm⟩
  | true => exact ⟨(localPrime p)⁻¹,rfl⟩

private theorem level_vertex {p m : ℕ} [Fact p.Prime] (hp : ¬p ∣ m) (i : Bool) (g : Gamma m) :
    arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp) (arithmeticVertex m p i g) = 1 := by
  have a := (arithmeticAmalgamEquiv hp (Monoid.PushoutI.of i g)).property
  have e := DFunLike.congr_fun (arithmeticRealization_vertex m p (Fact.out : p.Prime).ne_zero i) g
  exact e ▸ a

/-- For every principal level prime to p, both true vertex images commute
with the p-diagonal in the relative elementary quotient. -/
theorem diagonal_vertex {p m : ℕ} [Fact p.Prime] (hp : ¬p ∣ m) (i : Bool) (g : Gamma m) :
    Commute (symbol p m (torus (localPrime p))) (symbol p m (arithmeticVertex m p i g)) := by
  have pr : p.Prime := Fact.out
  have mp : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hp (h ▸ dvd_zero _))
  let cop := pr.coprime_iff_not_dvd.mpr hp
  let x := arithmeticVertex m p i g
  let a := g.val 0 0
  let b := g.val 0 1
  have ax : x 0 0 = (a:localized p) := vertex0 i g
  obtain ⟨u,bx⟩ := vertex1 (p := p) i g
  change x 0 1 = (u:localized p) * (b:localized p) at bx
  have hx : arithmeticReduction cop x = 1 := level_vertex hp i g
  have cpA : IsCoprime (m:ℤ) a := (ZMod.isUnit_intCast_iff_isCoprime a m).mp
    (by rw [(Gamma_mem.mp g.property).1]; exact isUnit_one)
  have cpB : IsCoprime b a := (g.val.isCoprime_row 0).symm
  have cp : IsCoprime (b*(m:ℤ)) a := cpB.mul_left cpA
  by_cases zero : b = 0
  · have unit : IsUnit a := by simpa only [zero,isCoprime_zero_left] using cpB
    have div : x 0 0 ∣ ((localPrime p:localized p)^(2*1)-1) := ax ▸
      (unit.map (Int.castRingHom (localized p))).dvd
    simpa using commute_of_top_dvd (localPrime p) x hx 1 div
  · apply commute_of_prime_avoidance
    intro ℓ prime
    obtain ⟨k,v,avoid,dv⟩ := adjust_entry pr a (b*(m:ℤ)) (mul_ne_zero zero (by exact_mod_cast mp.ne')) cp prime
    let t := (v:localized p)*↑u⁻¹
    let y := x * low ((m:localized p)*t)
    have hy : arithmeticReduction cop y = 1 := by simp [y,hx,level_lower]
    have first : y 0 0 = ((a + b*m*v:ℤ):localized p) := by
      change (x.val * !![1,0;(m:localized p)*t,1]) 0 0 = _
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      change x 0 0 * 1 + x 0 1*((m:localized p)*t) = _
      rw [mul_one,ax,bx,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
      dsimp only [t]
      linear_combination ((b:localized p)*m*v)*u.mul_inv
    have d : y 0 0 ∣ ((localPrime p:localized p)^(2*k)-1) := by
      rw [first]
      simpa [localPrime] using map_dvd (Int.castRingHom (localized p)) dv
    have e : symbol p m y = symbol p m x := by change symbol p m (x*low ((m:localized p)*t)) = _; rw [map_mul,symbol_lower,mul_one]
    exact ⟨k,avoid,e ▸ commute_of_top_dvd (localPrime p) y hy k d⟩

/-- Serre's diagonal commutation statement in the actual S-arithmetic principal
congruence group over ℚ. The diagonal itself centralizes this image. -/
theorem diagonal_centralizes {p m : ℕ} [Fact p.Prime] (hp : ¬p ∣ m) (x : SL(2,localized p))
    (hx : arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp) x = 1) :
    Commute (symbol p m (torus (localPrime p))) (symbol p m x) := by
  let z := symbol p m (torus (localPrime p))
  let C := (Subgroup.centralizer {z}).comap (symbol p m)
  have vert (i : Bool) : (arithmeticVertex m p i).range ≤ C := by
    rintro _ ⟨g,rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (diagonal_vertex hp i g).symm
  have all : (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker ≤ C := by
    rw [← arithmetic_range_eq_ker hp,arithmeticRealization_range]
    exact sup_le (vert false) (vert true)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (all hx : symbol p m x ∈ Subgroup.centralizer {z})).symm

end OggCES.CDT.Mennicke
