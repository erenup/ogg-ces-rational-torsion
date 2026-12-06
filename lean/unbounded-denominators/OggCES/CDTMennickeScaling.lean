module

public import OggCES.CDTMennickeElementary

/-! Rational change of variables on relative elementary subgroups,
expressed by integral matrix coordinates. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Mennicke
open Matrix OggCES.CDT.Ihara
open scoped MatrixGroups
variable {R : Type*} [CommRing R]

/-- Conjugation by diag(1/r,1), with both resulting matrices integral. -/
structure Rescales (r : R) (x y : SL(2,R)) : Prop where
  aa : x 0 0 = y 0 0
  ab : x 0 1 = r*y 0 1
  ba : r*x 1 0 = y 1 0
  bb : x 1 1 = y 1 1

theorem Rescales.mul {r : R} {x y z w : SL(2,R)} (h : Rescales r x y) (k : Rescales r z w) :
    Rescales r (x*z) (y*w) := by
  constructor
  all_goals simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals simp only [h.aa,h.ab,← h.ba,h.bb,k.aa,k.ab,← k.ba,k.bb]; ring

theorem Rescales.inv {r : R} {x y : SL(2,R)} (h : Rescales r x y) :
    Rescales r x⁻¹ y⁻¹ := by
  constructor <;> rw [Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.SpecialLinearGroup.SL2_inv_expl]
  · exact h.bb
  · change -(x 0 1) = r * -(y 0 1)
    rw [h.ab,mul_neg]
  · change r * -(x 1 0) = -(y 1 0)
    rw [mul_neg,h.ba]
  · exact h.aa

theorem Rescales.unique [IsDomain R] {r : R} (hr : r ≠ 0) {x y z : SL(2,R)}
    (h : Rescales r x y) (k : Rescales r x z) : y = z := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.aa.symm.trans k.aa
  · exact mul_left_cancel₀ hr (h.ab.symm.trans k.ab)
  · exact h.ba.symm.trans k.ba
  · exact h.bb.symm.trans k.bb

/-- Every localized column is a scalar multiple of a primitive integral column. -/
theorem primitive_integral_column (p : ℕ) (x y : localized p) :
    ∃ (d : localized p) (g : SL(2,ℤ)), x = d*(g 0 0:localized p) ∧ y = d*(g 1 0:localized p) := by
  obtain ⟨a,b,s,ha,hb⟩ := IsLocalization.surj₂ (Submonoid.powers (p:ℤ)) (localized p) x y
  let j := algebraMap ℤ (localized p)
  have unit : IsUnit (j s.val) := IsLocalization.map_units (localized p) s
  have cancel : (↑unit.unit⁻¹:localized p)*j s.val=1 := by simpa only [unit.unit_spec] using unit.unit.inv_mul
  by_cases z : b = 0
  · have yz : y = 0 := by apply unit.mul_left_injective; simpa [z] using hb
    exact ⟨x,1,by simp,by simp [yz]⟩
  obtain ⟨d,a',b',_,hprim,ha',hb'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a z)
  obtain ⟨g,ga,gb⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hprim).exists_SL2_col 0
  refine ⟨(d:localized p)*↑unit.unit⁻¹,g,?_,?_⟩
  · apply unit.mul_left_injective
    change x * j s.val = _ * j s.val
    rw [ha,ha',ga]
    rw [RingHom.ext_int (algebraMap ℤ (localized p)) (Int.castRingHom (localized p))]
    simp only [map_mul,map_natCast]
    linear_combination - (d:localized p) * (a':localized p) * cancel
  · apply unit.mul_left_injective
    change y * j s.val = _ * j s.val
    rw [hb,hb',gb]
    rw [RingHom.ext_int (algebraMap ℤ (localized p)) (Int.castRingHom (localized p))]
    simp only [map_mul,map_natCast]
    linear_combination - (d:localized p) * (b':localized p) * cancel

theorem transvection (g : SL(2,R)) (x : R) :
    (g*unip x*g⁻¹).val =
      !![1-g 0 0*g 1 0*x,(g 0 0)^2*x; -(g 1 0)^2*x,1+g 0 0*g 1 0*x] := by
  have det : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa only [det_fin_two] using g.property
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
  change (g.val * !![1,x;0,1] * !![g 1 1,-g 0 1;-g 1 0,g 0 0]) i j = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> first | linear_combination det | ring

private def preimageRel (r : R) (H : Subgroup SL(2,R)) : Subgroup SL(2,R) where
  carrier := {x | ∃ y ∈ H, Rescales r x y}
  one_mem' := ⟨1,H.one_mem,by constructor <;> simp⟩
  mul_mem' := by rintro x z ⟨y,hy,h⟩ ⟨w,hw,k⟩; exact ⟨y*w,H.mul_mem hy hw,h.mul k⟩
  inv_mem' := by rintro x ⟨y,hy,h⟩; exact ⟨y⁻¹,H.inv_mem hy,h.inv⟩

/-- Lowering the upper-right coordinate by the integer r sends all relative
elementary matrices of level m*r into the relative elementary subgroup of
level m. This includes conjugates by arbitrary matrices over ℤ[1/p]. -/
theorem scale_elementary (p m r : ℕ) (x : SL(2,localized p)) (hx : x ∈ elem p (m*r)) :
    ∃ y ∈ elem p m, Rescales (r:localized p) x y := by
  suffices inc : elem p (m*r) ≤ preimageRel (r:localized p) (elem p m) from inc hx
  apply (Subgroup.closure_le (K := preimageRel (r:localized p) (elem p m))).2
  intro z hz
  obtain ⟨_,⟨t,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  obtain ⟨d,k,ha,hc⟩ := primitive_integral_column p (g 0 0) ((r:localized p)*g 1 0)
  let h := fullVertex p false k
  change g 0 0 = d*h 0 0 at ha
  change (r:localized p)*g 1 0 = d*h 1 0 at hc
  let v := (m:localized p)*(t*d^2)
  refine ⟨h*unip v*h⁻¹, (inferInstance : (elem p m).Normal).conj_mem _ (upper_mem p m _) _,?_⟩
  constructor <;> simp only [transvection,Nat.cast_mul] 
  · change 1-g 0 0*g 1 0*((m:localized p)*r*t) = 1-h 0 0*h 1 0*v
    rw [ha]
    dsimp only [v]
    linear_combination -(m:localized p)*t*d*h 0 0*hc
  · change (g 0 0)^2*((m:localized p)*r*t) = (r:localized p)*((h 0 0)^2*v)
    rw [ha]
    dsimp only [v]
    ring
  · change (r:localized p)*(-(g 1 0)^2*((m:localized p)*r*t)) = -(h 1 0)^2*v
    dsimp only [v]
    linear_combination -(m:localized p)*t*((r:localized p)*g 1 0+d*h 1 0)*hc
  · change 1+g 0 0*g 1 0*((m:localized p)*r*t) = 1+h 0 0*h 1 0*v
    rw [ha]
    dsimp only [v]
    linear_combination (m:localized p)*t*d*h 0 0*hc
end OggCES.CDT.Mennicke
