import OggCES.CDTKummerDegreeStep
import OggCES.CDTSparsePrimeGrowth
import OggCES.CDTIharaBorel

/-! For a Kummer radical of prime degree at least five, the geometric
degree argument only needs the ordinary two-vertex map on elementary abelian
quotients. No strengthened three-component Ihara lemma is assumed here. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup Ihara Function
open scoped MatrixGroups Topology
attribute [local instance 2000] rModule mModule
set_option maxHeartbeats 2300000

/-- The two degeneracy maps on elementary abelian quotients unramified at
cusps of principal level, only at auxiliary primes congruent to two. -/
def RadicalIhara (ℓ : ℕ) : Prop :=
  ∀ (n p : ℕ) (K : KummerKernel n ℓ), 0<n → p.Prime → ¬p∣n → (p:ZMod ℓ)=2 →
    let f := QuotientGroup.mk' (K.group.subgroupOf (Gamma n))
    Surjective ((f.comp (vertexMap (p:=p) false)).prod (f.comp (vertexMap (p:=p) true)))

theorem radical_edgeLift_of_twoVertex {ℓ n p : ℕ} [Fact ℓ.Prime] (ihara : RadicalIhara ℓ)
    (K : KummerKernel n ℓ) (hn : 0<n) (prime : p.Prime) (good : ¬p∣n)
    (cls : (p:ZMod ℓ)=2) : K.EdgeLift p := by
  let _ : Fact p.Prime := ⟨prime⟩
  have _ := K.finite
  let f := QuotientGroup.mk' (K.group.subgroupOf (Gamma n))
  have cop : ℓ.Coprime (p-1) := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr (by
    intro dv
    have z := (ZMod.natCast_eq_zero_iff (p-1) ℓ).mpr dv
    rw [Nat.cast_sub prime.one_le,Nat.cast_one,cls] at z
    norm_num at z)
  obtain ⟨j,card⟩ := K.isPGroup_quotient.exists_card_eq
  apply K.edgeLift_of_joint (prime.coprime_iff_not_dvd.mpr good).symm
  exact jointEdgeMap_surjective_of_coprime good K.principal K.width f
    (fun h ↦ (QuotientGroup.eq_one_iff _).mpr h.property) (ihara n p K hn prime good cls)
    (card ▸ cop.pow_left j)

theorem congruence_of_principal_actions_at_levels {ℓ N : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hn : 0<N)
    (finite : ∀ n, FiniteDimensional base (R n))
    (upper : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 0<n → (Module.finrank base (R n):ℝ) ≤
      C*(1+Real.log n)*(Module.finrank base (M n):ℝ))
    (Good : ℕ → Prop) (start : Good (2*N))
    (growth : ∀ n p : ℕ, Good n → 0<n → p.Prime → ¬p∣n → (p:ZMod ℓ)=2 → Good (n*p))
    (lift : ∀ (n p : ℕ) (K : KummerKernel n ℓ), Good n → 0<n → p.Prime → ¬p∣n → (p:ZMod ℓ)=2 → K.EdgeLift p)
    (a : BoundedForm (2*N)) (actions : PrincipalActions (2*N) ℓ a.f) :
    a.f ∈ congruence 0 := by
  by_contra exc
  let _ := finite
  have hu : IsUnit (2:ZMod ℓ) := isUnit_iff_ne_zero.mpr fun e ↦ by
    have dv := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (show ((2:ℕ):ZMod ℓ)=0 by simpa using e)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  obtain ⟨p,mono,props,small⟩ := progression_frequently_small hu
  let b := 2*N+1
  let L := radicalLevel N b p
  have pos (j : ℕ) : 0<L j := radicalLevel_pos hn b (fun t ↦ (props t).1.pos) j
  have divides (j : ℕ) : N∣L j := dvd_mul_right _ _
  have good (j : ℕ) : Good (2*L j) := by
    induction j with
    | zero => simpa only [L,radicalLevel_zero] using start
    | succ j ih =>
      have step := growth (2*L j) (p (j+b)) ih (Nat.mul_pos (by decide : 0<2) (pos j)) (props _).1
        (prime_not_dvd_radicalLevel hn mono (fun t ↦ (props t).1) j) (props _).2
      simpa only [L,radicalLevel_succ,Nat.mul_assoc] using step
  let A (j : ℕ) := ∃ h : 0<L j, ∃ K : KummerKernel (2*L j) ℓ,
    K.group ≤ stabilizer a.f ∧ 2^j ≤ K.relativeDegree h
  have all (j : ℕ) : A j := by
    induction j with
    | zero =>
      let K := a.kernelOfActions (by positivity) actions
      have start : L 0=N := radicalLevel_zero .. 
      unfold A
      rw [start,pow_zero]
      exact ⟨hn,K,a.kernelOfActions_fixes _ actions,K.relativeDegree_pos hn⟩
    | succ j ih =>
      obtain ⟨_,K,fix,low⟩ := ih
      have pk := (props (j+b)).1
      have nd := prime_not_dvd_radicalLevel hn mono (fun t ↦ (props t).1) j
      have edge := lift _ _ K (good j) (Nat.mul_pos (by decide : 0<2) (pos j)) pk nd (props _).2
      obtain ⟨D,dk,bd⟩ := K.double_of_actions hn (pos j) pk.pos a (divides j) actions exc fix edge
      have step : L (j+1)=L j*p (j+b) := radicalLevel_succ .. 
      unfold A
      rw [step]
      exact ⟨Nat.mul_pos (pos j) pk.pos,D,dk.trans fix,(show 2^(j+1) ≤ 2*K.relativeDegree (pos j) by
        rw [pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ low).trans bd⟩
  obtain ⟨C,cpos,bd⟩ := upper
  apply sparse_doubling_contradiction hn b mono (fun t ↦ (props t).1) small cpos
  intro j
  obtain ⟨_,K,_,low⟩ := all j
  have _ := finite (L j)
  let _ : FiniteDimensional base (M (L j)) := intermediate_finite (principal_le_weak (L j))
  have deg := Nat.div_mul_cancel (IntermediateField.finrank_dvd_of_le_right (K.principal_le_fixedField (pos j)))
  have fm := IntermediateField.inclusion (K.fixedField_le_weak (pos j))
  have rank := LinearMap.finrank_le_finrank_of_injective (f:=fm.toLinearMap) fm.injective
  have leR : 2^j * Module.finrank base (M (L j)) ≤ Module.finrank base (R (L j)) :=
    (Nat.mul_le_mul_right _ low).trans (deg ▸ rank)
  apply (le_of_mul_le_mul_right ?_ (show 0<(Module.finrank base (M (L j)):ℝ) by exact_mod_cast finite_field_rank_pos base (M (L j))))
  exact (show (2:ℝ)^j*Module.finrank base (M (L j)) ≤ Module.finrank base (R (L j)) by exact_mod_cast leR).trans (bd _ (pos j))

theorem congruence_of_principal_actions_degree_bounds {ℓ N : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hn : 0<N)
    (finite : ∀ n, FiniteDimensional base (R n))
    (upper : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 0<n → (Module.finrank base (R n):ℝ) ≤
      C*(1+Real.log n)*(Module.finrank base (M n):ℝ))
    (ihara : RadicalIhara ℓ) (a : BoundedForm (2*N)) (actions : PrincipalActions (2*N) ℓ a.f) :
    a.f ∈ congruence 0 :=
  congruence_of_principal_actions_at_levels large hn finite upper (fun _ ↦ True) trivial
    (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ K _ pos p good cls ↦ radical_edgeLift_of_twoVertex ihara K pos p good cls) a actions

theorem congruence_of_radical_degree_bounds {ℓ N : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hn : 0<N)
    (finite : ∀ n, FiniteDimensional base (R n))
    (upper : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 0<n → (Module.finrank base (R n):ℝ) ≤
      C*(1+Real.log n)*(Module.finrank base (M n):ℝ))
    (ihara : RadicalIhara ℓ) (a : BoundedForm (2*N)) (inv : Gamma (2*N) ≤ stabilizer (a.f^ℓ)) :
    a.f ∈ congruence 0 :=
  congruence_of_principal_actions_degree_bounds large hn finite upper ihara a
    (a.principalActions_of_power (Fact.out : ℓ.Prime).pos inv)

theorem congruence_of_odd_radical {ℓ N : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hn : 0<N)
    (disks : ∀ n : ℕ, 2 ≤ n → ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 1, deriv F z ≠ 0) ∧ Schwarz.scale n ≤ ‖deriv F 0‖ ∧
      ∀ z ∈ Metric.ball 0 1, F z^n ≠ 1)
    (ihara : RadicalIhara ℓ) (a : BoundedForm (2*N)) (inv : Gamma (2*N) ≤ stabilizer (a.f^ℓ)) :
    a.f ∈ congruence 0 := by
  obtain ⟨finite,upper⟩ := weak_relative_degree principal_le_weak disks
  exact congruence_of_radical_degree_bounds large hn finite upper ihara a inv

end OggCES.CDT.WeakFields
