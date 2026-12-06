import OggCES.HeckeDividedBranches

/-! The Fricke involution on the rational Fourier field and its action on
the intermediate degeneracy coordinates. -/

section
noncomputable section

namespace OggCES.J0.FourierFricke

open UpperHalfPlane Function Filter HeckeBranches Polynomial
open scoped MatrixGroups Topology Polynomial

variable {N : ℕ} (hn : 0 < N)

local notation "K" => GlobalTate.field ℚ N hn.ne'

def arg (w : ℂ) : ℂ := -((N:ℂ)*w)⁻¹

include hn in
def point (w : ℍ) : ℍ := ⟨arg (N:=N) w, by
  have t := (ModularGroup.S • dilatePoint N hn w).im_pos
  rw [UpperHalfPlane.modular_S_smul] at t
  change 0 < ((-((N:ℂ)*w))⁻¹).im at t
  simpa only [arg,inv_neg] using t⟩

theorem point_eq (w : ℍ) : point hn w = ModularGroup.S • dilatePoint N hn w := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  change -((N:ℂ)*w)⁻¹ = (-((N:ℂ)*w))⁻¹
  rw [inv_neg]

theorem point_coe (w : ℍ) : (point hn w : ℂ) = arg (N := N) w := rfl

include hn in
theorem arg_analytic (z : ℍ) : AnalyticAt ℂ (arg (N := N)) (z:ℂ) := by
  have nz : (N:ℂ)*z ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') z.ne_zero
  exact ((analyticAt_const.mul analyticAt_id).inv nz).neg

include hn in
theorem arg_inj : Injective (arg (N := N)) := by
  intro x y eq
  exact mul_left_cancel₀ (show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne') (inv_injective (neg_injective eq))

def germ (z : ℍ) : K →+* DiscCenter.germs (z:ℂ) :=
  let pull := BadHecke.changeParameter (z:ℂ) (arg (N := N)) (arg_analytic hn z) (arg_inj hn)
  pull.comp (rational hn (point hn z) 1)

theorem germ_value (z : ℍ) (x : K) (f : ℍ → ℂ)
    (h : (rational hn (point hn z) 1 x).val =
      ((f ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (point hn z : ℂ)) ℂ)) :
    (germ hn z x).val =
      ((fun w : ℂ ↦ f (point hn (ofComplex w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  change (rational hn _ 1 x).val.compTendsto (arg (N := N))
    (BadHecke.parameter_tendsto _ _ (arg_analytic hn z) (arg_inj hn)) = _
  rw [h]
  change ((fun w : ℂ ↦ f (ofComplex (arg (N := N) w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) = _
  apply Germ.coe_eq.mpr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw
  have pos : 0 < w.im := hw
  have eq : arg (N := N) w = (point hn (ofComplex w) : ℂ) := by rw [point_coe,ofComplex_apply_of_im_pos pos]
  change f (ofComplex (arg (N := N) w)) = _
  rw [eq,ofComplex_apply]

theorem germ_first (z : ℍ) : germ hn z (first hn) = rational hn z 1 (second hn) := by
  apply Subtype.ext
  rw [germ_value hn z _ analyticJ (first_germ hn _ 1),second_germ]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  funext w
  simp only [point_eq,analyticJ_invariant,one_smul]

theorem germ_second (z : ℍ) : germ hn z (second hn) = rational hn z 1 (first hn) := by
  apply Subtype.ext
  rw [germ_value hn z _ (analyticJ ∘ dilatePoint N hn) (by simpa only [Function.comp_def,one_smul] using second_germ hn _ 1),first_germ]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  funext w
  simp only [point_eq,comp_apply,JFourier.dilate_inversion,analyticJ_invariant]

def swapped : ℚ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Rat.castHom K) (second hn)) (first hn)

theorem interchanges (z : ℍ) : (germ hn z).comp (polynomialValue hn) = (rational hn z 1).comp (swapped hn) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simpa only [RingHom.comp_apply,polynomialValue,swapped,coe_eval₂RingHom,eval₂_C,eval₂_X] using germ_first hn z
  · simpa only [RingHom.comp_apply,polynomialValue,swapped,coe_eval₂RingHom,eval₂_X] using germ_second hn z

theorem preimage (z : ℍ) (x : K) : ∃ y : K, rational hn z 1 y = germ hn z x := by
  obtain ⟨P,Q,_,e⟩ := rational_expression hn x
  refine ⟨swapped hn P / swapped hn Q,?_⟩
  rw [← e,map_div₀,map_div₀]
  congr 1
  · exact (RingHom.congr_fun (interchanges hn z) P).symm
  · exact (RingHom.congr_fun (interchanges hn z) Q).symm

def transformAt (z : ℍ) : K →+* K where
  toFun := fun x ↦ (preimage hn z x).choose
  map_zero' := (rational hn z 1).injective (by rw [(preimage hn z 0).choose_spec,map_zero,map_zero])
  map_one' := (rational hn z 1).injective (by rw [(preimage hn z 1).choose_spec,map_one,map_one])
  map_add' := fun x y ↦ (rational hn z 1).injective (by rw [(preimage hn z (x+y)).choose_spec,map_add,map_add,
    (preimage hn z x).choose_spec,(preimage hn z y).choose_spec])
  map_mul' := fun x y ↦ (rational hn z 1).injective (by rw [(preimage hn z (x*y)).choose_spec,map_mul,map_mul,
    (preimage hn z x).choose_spec,(preimage hn z y).choose_spec])

theorem at_first (z : ℍ) : transformAt hn z (first hn) = second hn :=
  (rational hn z 1).injective ((preimage hn z _).choose_spec.trans (germ_first hn z))

theorem at_second (z : ℍ) : transformAt hn z (second hn) = first hn :=
  (rational hn z 1).injective ((preimage hn z _).choose_spec.trans (germ_second hn z))

def involution : K ≃+* K :=
  let z : ℍ := ⟨Complex.I,by simp⟩
  let f := transformAt hn z
  have e : f.comp f = RingHom.id K := field_ext hn _ _
    (by simp only [f,RingHom.comp_apply,at_first,at_second,RingHom.id_apply])
    (by simp only [f,RingHom.comp_apply,at_first,at_second,RingHom.id_apply])
  { f with invFun := f, left_inv := RingHom.congr_fun e, right_inv := RingHom.congr_fun e }

theorem first_map : involution hn (first hn) = second hn := at_first hn _
theorem second_map : involution hn (second hn) = first hn := at_second hn _

end OggCES.J0.FourierFricke
