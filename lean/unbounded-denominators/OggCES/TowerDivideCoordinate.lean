module
public import OggCES.TranslatedTowerRoot
public import OggCES.CDTIharaAmalgam

/-! The coordinate change z ↦ z/r on the arithmetic Fourier field carries
the rational translation to the ordinary parabolic action. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup
open scoped Topology MatrixGroups
variable {r : ℕ} (hr : 0 < r)

def dividePoint (z : ℍ) : ℍ :=
  ⟨(z:ℂ)/r,by
    change 0 < ((z:ℂ) / ((r:ℝ):ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos z.im_pos (by exact_mod_cast hr)⟩

@[simp] theorem divide_dilatePoint (z : ℍ) : dividePoint hr (dilatePoint r hr z) = z := by
  apply UpperHalfPlane.ext
  change (r:ℂ)*z/r=z
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']

@[simp] theorem dilate_dividePoint (z : ℍ) : dilatePoint r hr (dividePoint hr z) = z := by
  apply UpperHalfPlane.ext
  change (r:ℂ)*((z:ℂ)/r)=z
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']

private theorem congruence_iff_stabilizer (f : ℍ → ℂ) :
    f ∈ congruence 0 ↔ ∃ w : ℕ, 0 < w ∧ Gamma w ≤ CDT.stabilizer f := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun g hg z ↦ by simpa [SL_slash_apply] using congrFun (h g hg) z⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,fun g hg ↦ funext fun z ↦ by simpa [SL_slash_apply] using h hg z⟩

theorem congruence_dividePoint {f : ℍ → ℂ} (hf : IsCongruenceMeromorphicFunction f) :
    IsCongruenceMeromorphicFunction (f ∘ dividePoint hr) := by
  have c : ComplexFourier.AtAllCusps f := by
    intro g
    simpa only [show f ∣[(0:ℤ)] g = fun z ↦ f (g • z) by funext z; simp [SL_slash_apply]] using hf.2.2 g
  refine ⟨?_,fun z ↦ ?_,fun g ↦ ?_⟩
  · apply (congruence_iff_stabilizer _).2
    apply (CDT.Ihara.dilated_congruence_iff _ hr).1
    simpa only [comp_assoc,show dividePoint hr ∘ dilatePoint r hr = id from funext (divide_dilatePoint hr),comp_id]
      using (congruence_iff_stabilizer f).1 hf.1
  · have m : MeromorphicAt (f ∘ ofComplex) ((z:ℂ)/r) := hf.2.1 (dividePoint hr z)
    have h := m.comp_analyticAt (g := fun q : ℂ ↦ q/r) analyticAt_id.div_const
    apply h.congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with q hq
    have hq' : 0 < (q/(r:ℂ)).im := (dividePoint hr ⟨q,hq⟩).im_pos
    change f (ofComplex (q/r)) = f (dividePoint hr (ofComplex q))
    congr 1
    apply UpperHalfPlane.ext
    simp [dividePoint,ofComplex_apply_of_im_pos hq,ofComplex_apply_of_im_pos hq']
  · have e : f ∘ dividePoint hr = (fun v ↦ f (ModularGroup.S • (dilatePoint r hr (ModularGroup.S • v)))) := by
      funext z
      apply congrArg f
      apply UpperHalfPlane.ext
      simp only [dividePoint,dilatePoint,modular_S_smul,mul_neg,inv_neg,neg_neg,mul_inv_rev,inv_inv]
      ring
    have a := ((c.transform ModularGroup.S).dilate hr).transform ModularGroup.S g
    rw [show (f ∘ dividePoint hr) ∣[(0:ℤ)] g = fun z ↦ (f ∘ dividePoint hr) (g • z) by
      funext z; simp [SL_slash_apply],e]
    exact a

theorem Represents.dividePoint {w : ℕ} {f : ℍ → ℂ} {x : Laurent} (rep : Represents w f x) :
    Represents (w*r) (f ∘ CongruenceFourier.dividePoint hr) x := by
  obtain ⟨Y,U,t,c,hY,other⟩ := rep
  refine ⟨Y,U,t,c,fun z ↦ ?_,other⟩
  rw [comp_apply,hY]
  apply congrArg Y
  simp [Periodic.qParam,CongruenceFourier.dividePoint,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

def divideExponent (r : ℕ) : ℚ →+ ℚ where
  toFun q := q/r
  map_zero' := zero_div _
  map_add' _ _ := add_div ..

theorem divideOrder (hr : 0 < r) (p q : ℚ) : divideExponent r p ≤ divideExponent r q ↔ p ≤ q :=
  div_le_div_iff_of_pos_right (by exact_mod_cast hr)

def divideHahn (hr : 0 < r) : PuiseuxAmbient →+* PuiseuxAmbient :=
  HahnSeries.embDomainRingHom (divideExponent r)
    (fun a b e ↦ le_antisymm ((divideOrder hr a b).mp e.le) ((divideOrder hr b a).mp e.ge)) (divideOrder hr)

theorem divideHahn_coeff (x : PuiseuxAmbient) (a : ℚ) : (divideHahn hr x).coeff (a/r) = x.coeff a :=
  HahnSeries.embDomain_mk_coeff (f := (divideExponent r : ℚ → ℚ)) _ (divideOrder hr)

theorem divideHahn_series {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ) :
    divideHahn hr (seriesAt hw S) = seriesAt (Nat.mul_pos hw hr) S := by
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  ext q
  obtain ⟨p,rfl⟩ : ∃ p : ℚ, p/r=q := ⟨q*r,by field_simp⟩
  rw [divideHahn_coeff]
  have rel (n : ℕ) : (n:ℚ)/((w*r:ℕ):ℚ) = (n:ℚ)/w/r := by rw [Nat.cast_mul,div_div]
  by_cases h : ∃ n : ℕ, (n:ℚ)/w=p
  · obtain ⟨n,rfl⟩ := h
    rw [series_coeff,← rel,series_coeff]
  · rw [series_coeff_zero hw _ _ (by simpa using h),series_coeff_zero _ _ _ (fun n e ↦ h ⟨n,by
          rw [rel] at e
          exact (div_left_inj₀ rn).mp e⟩)]

theorem divideHahn_embed {w : ℕ} (hw : 0 < w) (x : Laurent) :
    divideHahn hr (embedAt hw x) = embedAt (Nat.mul_pos hw hr) x := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,embed_series,divideHahn_series hr]

def TowerGenerator.divide (i : TowerGenerator) : TowerGenerator :=
  ⟨⟨i.width*r,Nat.mul_pos i.width.property hr⟩,_,congruence_dividePoint hr i.modular,i.fourier,i.represents.dividePoint hr⟩

def towerDivide (hr : 0 < r) : tower →+* tower :=
  ((divideHahn hr).comp tower.subtype).codRestrict tower fun a ↦ by
    rw [← representative_value a]
    exact (divideHahn_embed hr (towerRepresentative a).width.property (towerRepresentative a).fourier) ▸
      ((towerRepresentative a).divide hr).value.property

theorem towerDivide_generator (i : TowerGenerator) : towerDivide hr i.value = (i.divide hr).value :=
  Subtype.ext (divideHahn_embed hr i.width.property i.fourier)

theorem divide_shift (a : tower) :
    towerDivide hr (rationalShift hr a) = modularSlash ModularGroup.T (towerDivide hr a) := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective a
  rw [rationalShift_generator,towerDivide_generator,towerDivide_generator,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  simp only [TowerGenerator.divide,TowerGenerator.rationalTranslate,TowerGenerator.slash_f,comp_apply,
    RationalTranslation.translate,SL_slash_apply,neg_zero,zpow_zero,mul_one]
  apply congrArg i.f
  apply UpperHalfPlane.ext
  have et : ((ModularGroup.T • z : ℍ):ℂ) = 1+(z:ℂ) := by rw [modular_T_smul,coe_vadd,Complex.ofReal_one]
  simpa only [coe_vadd,dividePoint,Complex.ofReal_inv,Complex.ofReal_natCast,add_div,one_div] using
    congrArg (fun t : ℂ ↦ t/r) et.symm

/-- Coordinate change is equivariant for the two integral matrices related
by conjugation with diag(r,1). -/
theorem divide_slash {g h : SL(2,ℤ)} (rel : DilationRel r g h) (a : tower) :
    towerDivide hr (modularSlash g a) = modularSlash h (towerDivide hr a) := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective a
  rw [modularSlash_value,towerDivide_generator,towerDivide_generator,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  simp only [TowerGenerator.divide,TowerGenerator.slash_f,comp_apply,
    SL_slash_apply,neg_zero,zpow_zero,mul_one]
  apply congrArg i.f
  have e := congrArg (dividePoint hr) (CDT.Ihara.dilation_smul hr rel (dividePoint hr z))
  simpa only [dilate_dividePoint,divide_dilatePoint] using e

theorem towerDivide_mem_descent {M : ℕ} {a : tower} (ha : a ∈ slashFixed (Gamma0 (r*M))) :
    towerDivide hr a ∈ slashFixed (descentSubgroup M r) := by
  intro h hh
  obtain ⟨g,hg,rel⟩ := (mem_descentSubgroup_iff_lift hr.ne' h).1 hh
  rw [← divide_slash hr rel,ha g hg]

/-- The inverse slash convention for the left group action accounts for
the inverse on the transformed root. -/
theorem translated_root_to_parabolic {a y : tower} {n : ℕ}
    (eqn : y^n = rationalShift hr a / a) :
    ∃ b : tower, b^n = modularGroupAction ModularGroup.T (towerDivide hr a) / towerDivide hr a := by
  let F := modularGroupAction ModularGroup.T
  let b := (F (towerDivide hr y))⁻¹
  refine ⟨b,?_⟩
  have h : (towerDivide hr y)^n = modularSlash ModularGroup.T (towerDivide hr a) / towerDivide hr a := by
    rw [← map_pow,eqn,map_div₀,divide_shift]
  have cancel : F (modularSlash ModularGroup.T (towerDivide hr a)) = towerDivide hr a := by
    change modularSlash ModularGroup.T⁻¹ (modularSlash ModularGroup.T _) = _
    rw [← modularSlash_mul,mul_inv_cancel,modularSlash_one]
  change (F (towerDivide hr y))⁻¹^n = _
  rw [inv_pow,← map_pow,h,map_div₀,cancel,inv_div]

end OggCES.J0.CongruenceFourier
