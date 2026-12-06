import OggCES.OrbitRootNormalization

/-! # Extracting arbitrary roots of finite multiplicative torsion in the congruence tower -/

noncomputable section
namespace OggCES.J0.CongruenceFourier

/-- All finite multiplicative torsion in the tower consists of algebraic constants,
and each of these constants admits a root of every positive degree in the tower. -/
theorem radical_of_finite_order {m k : ℕ} (mp : 0 < m) (kp : 0 < k) {x : tower} (tors : x^m = 1) :
    ∃ y : tower, y^k = x := by
  let _ : NeZero m := ⟨mp.ne'⟩
  have root := RationalTranslation.phase_primitive mp
  have prim : IsPrimitiveRoot (HahnSeries.C (RationalTranslation.phase m) : PuiseuxAmbient) m :=
    root.map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  obtain ⟨j, _, eqn⟩ := prim.eq_pow_of_pow_eq_one (show x.val^m = 1 from congrArg Subtype.val tors)
  let a := (RationalTranslation.phase m)^j
  have am : a^m = 1 := (pow_right_comm _ j m).trans (by rw [root.pow_eq_one, one_pow])
  have alg : IsAlgebraic ℚ a := IsAlgebraic.of_pow mp (by rw [am]; exact isAlgebraic_one)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a kp
  have ab : IsAlgebraic ℚ b := IsAlgebraic.of_pow kp (hb ▸ alg)
  refine ⟨(constantGenerator ⟨b, mem_algebraicClosure_iff.mpr ab⟩).value, Subtype.ext ?_⟩
  change (constantGenerator ⟨b, mem_algebraicClosure_iff.mpr ab⟩).value.val^k = x.val
  rw [constantGenerator_val, ← map_pow, hb]
  exact (map_pow (HahnSeries.C : ℂ →+* PuiseuxAmbient) _ j).trans eqn

/-- In particular an eighth power that is a sixteenth power has a square root
in the same tower, including its leading scalar. -/
theorem square_of_sixteenth_eq_eighth {v u : tower} (nv : v ≠ 0) (h : u^16 = v^8) :
    ∃ w : tower, w^2 = v := by
  have nu : u ≠ 0 := fun z ↦ (pow_ne_zero 8 nv) (h.symm.trans (by rw [z]; norm_num))
  have tors : (v/u^2)^8 = 1 := by rw [div_pow, ← pow_mul, show 2*8 = 16 by decide, h, div_self (pow_ne_zero _ nv)]
  obtain ⟨y, hy⟩ := radical_of_finite_order (by decide : 0 < 8) (by decide : 0 < 2) tors
  exact ⟨u*y, by rw [mul_pow, hy, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ nu)]⟩

end OggCES.J0.CongruenceFourier

