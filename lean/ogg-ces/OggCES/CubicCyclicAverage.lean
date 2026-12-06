import OggCES.CubicCuspNormalization
import OggCES.CubicArithmeticTranslates

/-! # Explicit cyclic descent of the normalized translated root

Writing y³=T(x)/x, the three normalized roots of Tʲ(x)/x are
1, y, yT(y). Their sum has constant coefficient three and is fixed by
coefficient Galois. Its inverse gives the Hilbert 90 correction.
-/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter CongruenceSubgroup ModularGroup
open scoped MatrixGroups
local notation "A" => modularGroupAction
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

private theorem symmetric_sum {x y w : tower} (period : A (T^3) x=x)
    (rational : ∀ σ : GalQ, towerGalois σ x=x) (py : y^3=A T x/x) (pw : w^3=A T⁻¹ x/x)
    (hy : Normalized y) (hw : Normalized w) (σ : GalQ) :
    towerGalois σ (1+y+w)=1+y+w := by
  have from_cube (a b : tower) (ha : Normalized a) (hb : Normalized b)
      (eqn : towerGalois σ (a^3)=b^3) : towerGalois σ a=b :=
    eq_of_cube_and_coeff (galois_coeff_zero σ a ha.coeff) hb.coeff ((map_pow ..).symm.trans eqn)
  rcases galois_permutation period σ (rational σ) with ⟨one,two⟩ | ⟨one,two⟩
  · rw [map_add,map_add,map_one,from_cube y y hy hy (by rw [py,map_div₀,one,rational σ]),
      from_cube w w hw hw (by rw [pw,map_div₀,two,rational σ])]
  · rw [map_add,map_add,map_one,from_cube y w hy hw (by rw [py,pw,map_div₀,one,rational σ]),
      from_cube w y hw hy (by rw [pw,py,map_div₀,two,rational σ])]
    abel

/-- If c_T is trivial and the divided Fourier expansion has integral
order, both factors descend arithmetically. All groups act on the actual tower. -/
theorem cyclic_factors {M : ℕ} (three : 3 ∣ M) (x : tower) (nx : x ≠ 0)
    (fixed : x ∈ slashFixed (descentSubgroup M 3)) (rational : ∀ σ : GalQ, towerGalois σ x=x)
    (order : ∃ k : ℤ, x.val.order=k) (trivial : IsTranslationCharacter M x 1) :
    ∃ b v : tower, b ≠ 0 ∧ v ≠ 0 ∧ b ∈ slashFixed (descentSubgroup M 3) ∧ v ∈ slashFixed (Gamma0 M) ∧
      (∀ σ : GalQ, towerGalois σ b=b) ∧ (∀ σ : GalQ, towerGalois σ v=v) ∧ x=v*b^3 := by
  obtain ⟨raw,root,law⟩ := trivial
  obtain ⟨y,py,hy,ly⟩ := normalize_translation_root nx order root law
  let w := y*A T y
  have hw : Normalized w := hy.mul hy.translate
  have fy : ∀ k : descentSubgroup M 3, A k.val y=y := fun k ↦ by simpa using ly k
  have period := (fixed_iff_action x).mp fixed ⟨T^3,translation_cube_mem M⟩
  have cycle : A T (A T x)=A T⁻¹ x := by
    rw [← act_mul]
    simpa only [show T^(2:ℤ)=T*T from by norm_num [pow_two],zpow_neg_one] using
      periodic_translate period 2 (-1) (by decide)
  have back : A T (A T⁻¹ x)=x := by rw [← act_mul,mul_inv_cancel,map_one]; rfl
  have nt : A T x ≠ 0 := (map_ne_zero _).mpr nx
  have pw : w^3=A T⁻¹ x/x := by
    change (y*A T y)^3=_
    rw [mul_pow,← map_pow,py,map_div₀,cycle]
    field_simp
  have norm : y*A T w=1 := by
    apply eq_of_cube_and_coeff (hy.mul hw.translate).coeff (by simp)
    rw [mul_pow,← map_pow,py,pw,map_div₀,back,one_pow]
    field_simp
  let B := 1+y+w
  have nB : B ≠ 0 := by
    intro zero
    have h := congrArg (fun a : tower ↦ a.val.coeff 0) zero
    change (1:PuiseuxAmbient).coeff 0+y.val.coeff 0+w.val.coeff 0=0 at h
    norm_num [hy.coeff,hw.coeff] at h
  have transB : y*A T B=B := by
    change y*A T (1+y+w)=1+y+w
    rw [map_add,map_add,map_one,mul_add,mul_add,mul_one,show y*A T y=w from rfl,norm]
    abel
  have geo : B ∈ slashFixed (descentSubgroup M 3) := by
    apply (fixed_iff_action B).mpr
    intro k
    change A k.val (1+y+y*A T y) = _
    rw [map_add,map_add,map_one,map_mul,fy,show T=(translation M).val from rfl,
      translated_action three (translation M) k,fy]
    rfl
  have ar := symmetric_sum period rational py pw hy hw
  let v := x*B^3
  have nv : v≠0 := mul_ne_zero nx (pow_ne_zero _ nB)
  have tv : A T v=v := by
    change A T (x*B^3)=_
    rw [map_mul,map_pow,← (eq_div_iff nx).mp py]
    calc _ = x*(y*A T B)^3 := by ring
         _ = v := by rw [transB]
  have vfix : v ∈ slashFixed (Gamma0 M) := by
    have sub : Gamma0 M ≤ FiniteOrbit.stabilizer A v := by
      rw [← gamma0_generated_by_translation M 3 (by decide),Subgroup.closure_le]
      rintro g (rfl | hg)
      · exact tv
      · change A g (x*B^3)=_
        rw [map_mul,map_pow,(fixed_iff_action x).mp fixed ⟨g,hg⟩,(fixed_iff_action B).mp geo ⟨g,hg⟩]
    exact (fixed_iff_action v).mpr (fun g ↦ sub g.property)
  refine ⟨B⁻¹,v,inv_ne_zero nB,nv,(slashFixed _).inv_mem geo,vfix,?_,?_,?_⟩
  · intro σ; rw [map_inv₀,ar σ]
  · intro σ
    change towerGalois σ (x*B^3)=_
    rw [map_mul,map_pow,ar σ,rational σ]
  · change x=x*B^3*(B⁻¹)^3
    rw [inv_pow,mul_inv_cancel_right₀ (pow_ne_zero 3 nB)]

end OggCES.J0.CubicDescent
