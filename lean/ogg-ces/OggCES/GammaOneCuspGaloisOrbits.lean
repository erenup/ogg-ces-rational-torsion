import OggCES.GammaOneFourierCuspColumns
import OggCES.GammaOneFourierCuspCover
import OggCES.GammaOneCuspSignedLabels
import OggCES.GammaOneBoundaryOrbitCoordinates

/-! # Rational Galois orbits of geometric cusps at odd level -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier ModularGroup
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]
local notation "G" => arithmeticGalois (x1FunctionField N)

/-- A unit multiple of the lower entry and the upper entry modulo its
denominator determine the orbit of the actual cusp. -/
theorem reaches_cusp_of_column {g h : SL(2,ℤ)} {d : ℕ} (hd : d ∣ N) (u w : (ZMod N)ˣ)
    (lo : (g 1 0 : ZMod N) = u.val*d) (lo' : (h 1 0 : ZMod N) = w.val*d)
    (top : (g 0 0 : ZMod d) = h 0 0) :
    ∃ σ : GaloisGroup, G σ • fourierCuspPlace N g = fourierCuspPlace N h := by
  let D := u / w
  obtain ⟨σ,hσ⟩ := exists_fourier_determinant N D
  obtain ⟨b,rel⟩ := exists_determinant_lift (NeZero.ne N) D g
  have dw : D.val*w.val = u.val := congrArg Units.val (div_mul_cancel u w)
  have bottom : (b 1 0 : ZMod N) = h 1 0 := by
    apply D.mul_right_inj.mp
    rw [← rel.2.2.1,lo,lo',← mul_assoc,dw]
  have upper : (b 0 0 : ZMod d) = h 0 0 := by
    have e := congrArg (ZMod.castHom hd (ZMod d)) rel.1
    simpa only [map_intCast] using (show ZMod.castHom hd (ZMod d) (b 0 0 : ZMod N) = (h 0 0 : ZMod d) from
      e.symm.trans (by simpa only [map_intCast] using top))
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp upper
  have diff : (h 0 0 : ZMod N) - (b 0 0 : ZMod N) = (d:ZMod N)*(k:ZMod N) := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ZMod N)) hk
  let s : ℤ := ((k:ZMod N)*w⁻¹.val).val
  have sm : (s : ZMod N) = (k:ZMod N)*w⁻¹.val := by
    change (((((k:ZMod N)*w⁻¹.val).val:ℕ):ℤ):ZMod N) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have product : ((k:ZMod N)*w⁻¹.val)*(w.val*d) = (k:ZMod N)*d := by
    calc
      _ = (k:ZMod N)*(w⁻¹.val*w.val)*d := by ring
      _ = _ := by simp
  have atop : ((T^s*b) 0 0 : ZMod N) = h 0 0 := by
    have entry : (T^s*b) 0 0 = b 0 0+s*b 1 0 := by
      simp [coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
    rw [entry,Int.cast_add,Int.cast_mul,sm,bottom,lo',product]
    linear_combination -diff
  have bot : ((T^s*b) 1 0 : ZMod N) = h 1 0 := by
    have entry : (T^s*b) 1 0 = b 1 0 := by simp
    rwa [entry]
  have translation : T^s ∈ Gamma1 N := by rw [Gamma1_mem]; simp [coe_T_zpow]
  exact ⟨σ,(fourierCuspPlace_galois N σ (hσ ▸ rel)).trans
    ((fourierCuspPlace_left b _ translation).symm.trans (fourierCuspPlace_of_column atop bot))⟩

private def orbitLabel (odd : Odd N) (g : SL(2,ℤ)) : SignedCuspLabel N := (exists_signed_cusp_label odd g).choose

private theorem orbitLabel_spec (odd : Odd N) (g : SL(2,ℤ)) :
    ∃ h : SL(2,ℤ), ∃ u : (ZMod N)ˣ, fourierCuspPlace N h = fourierCuspPlace N g ∧
      (h 0 0 : ZMod (orbitLabel odd g).denominator) = (orbitLabel odd g).numerator ∧
      (h 1 0 : ZMod N) = u.val*(orbitLabel odd g).denominator := by
  obtain ⟨h,u,sign,up,lo⟩ := (exists_signed_cusp_label odd g).choose_spec
  refine ⟨h,u,?_,up,lo⟩
  rcases sign with rfl|rfl
  · rfl
  · exact fourierCuspPlace_neg g

private theorem reaches_of_index (odd : Odd N) (g h : SL(2,ℤ))
    (eqn : (orbitLabel odd g).index = (orbitLabel odd h).index) :
    ∃ σ : GaloisGroup, G σ • fourierCuspPlace N g = fourierCuspPlace N h := by
  have lab := SignedCuspLabel.index_injective eqn
  obtain ⟨a,u,eg,ua,la⟩ := orbitLabel_spec odd g
  obtain ⟨b,w,eh,ub,lb⟩ := orbitLabel_spec odd h
  rw [← lab] at ub lb
  rw [← eg,← eh]
  exact reaches_cusp_of_column (orbitLabel odd g).dvd_level u w la lb (ua.trans ub.symm)

/-- For every odd positive level the invariant degree-zero cuspidal divisor
lattice injects into the integer lattice with one coordinate per signed nonzero residue. -/
theorem odd_level_cusp_coordinates (odd : Odd N) : HasCuspCoordinates N := by
  classical
  let lab (g : SL(2,ℤ)) := (orbitLabel odd g).index
  let point (i : Option {a : ℕ // a ∈ indices N}) :=
    if hit : ∃ g, lab g = i then fourierCuspPlace N hit.choose else infinityPlace N
  apply hasCuspCoordinates_of_orbit_cover point
  intro v pole
  obtain ⟨g,rfl⟩ := exists_fourierCuspPlace N v pole
  have hit : ∃ b, lab b = lab g := ⟨g,rfl⟩
  refine ⟨lab g,?_⟩
  dsimp only [point]
  rw [dif_pos hit]
  exact reaches_of_index odd hit.choose g hit.choose_spec

end OggCES.J1.Cuspidal

