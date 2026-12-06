import OggCES.CubicInertJUnit
import OggCES.TernaryLevelIndex
import OggCES.TernaryRealizedFactorization

/-! # The rational kernel of the cubic Euler-pattern map at all levels -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc LargePrime CubicDescent

private theorem index_without_inert {N : ℕ} (np : 0 < N) (shallow : ¬9 ∣ N)
    (none : ¬∃ s : ℕ, s ∣ N ∧ (s:ZMod 3)=2) : ¬3 ∣ (CongruenceSubgroup.Gamma0 N).index := by
  have one (q : ℕ) (hq : q.Prime) (d : q ∣ N) (ne : q ≠ 3) : (q:ZMod 3)=1 := by
    have n0 : (q:ZMod 3) ≠ 0 := fun z ↦ ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp
      ((ZMod.natCast_eq_zero_iff q 3).mp z)).symm
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x ≠ 2 → x = 1) _ n0 (fun e ↦ none ⟨q,d,e⟩)
  by_cases three : 3 ∣ N
  · obtain ⟨D,rfl⟩ := three
    have nt : ¬3 ∣ D := fun d ↦ shallow (Nat.mul_dvd_mul_left 3 d)
    exact three_good_index (Nat.pos_of_mul_pos_left np) (fun q hq d ↦
      one q hq (d.trans (dvd_mul_left D 3)) (fun e ↦ nt (e ▸ d)))
  · exact good_index np (fun q hq d ↦ one q hq d (fun e ↦ three (e ▸ d)))

/-- On the actual open modular curve a function with triple divisor splits exactly
when its cubic Euler pattern is the pattern of a rational modular unit. -/
theorem splits_iff_realized {N : ℕ} (np : 0 < N) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 3 f) :
    Splits (openDivisor np.ne') 3 f ↔ rationalFourierPattern 3 N f ∈ realized np := by
  constructor
  · rintro ⟨u,h,du,rfl⟩
    refine ⟨u,du,?_⟩
    ext n
    simp [map_nsmul,nsmul_eq_mul,show (3:ZMod 3)=0 by decide]
  intro mem
  by_cases nine : 9 ∣ N
  · exact splits_nine_of_realized np nine f allowed mem
  by_cases existsS : ∃ s : ℕ, s ∣ N ∧ (s:ZMod 3)=2
  · obtain ⟨s,div,res⟩ := existsS
    obtain ⟨u,k,h,du,fac⟩ := factor_with_j_of_realized np nine f allowed mem
    obtain ⟨v,w,dv,ej⟩ := splits_j_of_inert_divisor np div res
    refine ⟨u + k.val • v,k.val • w + h,by rw [map_add,du,map_nsmul,dv,nsmul_zero,add_zero],?_⟩
    rw [fac,ej,nsmul_add,nsmul_add,smul_comm k.val 3]
    abel
  exact splits_of_realized_prime_to_index np nine (index_without_inert np nine existsS) f allowed mem

/-- A cubic radical in the congruence tower gives a rational unit times a cube,
at any level, provided the open divisor is triple. -/
theorem splits_of_tower_cube {N : ℕ} (np : 0 < N) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 3 f)
    (root : ∃ x : CongruenceFourier.tower, x^3 = CubicCharacter.fieldEmbedding N f.toMul.val) :
    Splits (openDivisor np.ne') 3 f :=
  (splits_iff_realized np f allowed).mpr (((tower_cube_iff_zero np f allowed).mp root) ▸ (realized np).zero_mem)

end OggCES.J0.TernaryUnits
