import OggCES.DyadicCurveNormalization

/-! # Refining a unit square modulo four to integral étale charts -/

noncomputable section
namespace OggCES.DyadicCover
open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- A unit with a specified square lift modulo four takes the local étale
form on D(s) and on D(2). The lift s need not be a unit on the entire chart. -/
theorem unit_square_factor_on_basic_opens {R : Type*} [CommRing R] (u : Rˣ) (s w : R)
    (equal : u.val = s^2+4*w) (basic : IsUnit s ∨ IsUnit (2:R)) :
    ∃ a : Rˣ, ∃ v : R, IsUnit (1+4*v) ∧ u.val = a.val^2 * (1+4*v) := by
  have lift : ∃ a : Rˣ, ∃ b : R, u.val = a.val^2 + 4*b := by
    rcases basic with ⟨a,ha⟩ | ⟨d,hd⟩
    · exact ⟨a,w,ha.symm ▸ equal⟩
    · have inv : (4:R)*(d⁻¹).val^2 = 1 := by
        rw [show (4:R) = d.val^2 by rw [hd]; ring, ← mul_pow, d.mul_inv, one_pow]
      refine ⟨1,(d⁻¹).val^2 * (u.val-1),?_⟩
      rw [← mul_assoc, inv, one_mul, Units.val_one, one_pow]
      ring
  obtain ⟨a,b,hb⟩ := lift
  let v := (a⁻¹).val^2*b
  have inv : a.val^2*(a⁻¹).val^2 = 1 := by rw [← mul_pow, a.mul_inv, one_pow]
  have fac : u.val = a.val^2*(1+4*v) := calc
    _ = a.val^2 + 4 * (a.val^2*(a⁻¹).val^2)*b := by rw [inv]; simpa only [mul_one] using hb
    _ = _ := by dsimp only [v]; ring
  have isunit : IsUnit (a.val^2*(1+4*v)) := fac ▸ u.isUnit
  exact ⟨a,v,isUnit_of_mul_isUnit_right isunit,fac⟩

variable {X : Scheme.{0}} [IsIntegral X]

set_option backward.isDefEq.respectTransparency.types false in
/-- Every point of the affine chart has a genuine nonempty affine
neighbourhood on which the radicand satisfies the dyadic normalization
criterion. This also covers the characteristic-zero part of the chart. -/
theorem exists_square_chart_of_lift {U : X.Opens} (affine : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (g h : X.functionField) (hn : h ≠ 0) (u : (Γ(X,U))ˣ) (s w : Γ(X,U))
    (equal : u.val = s^2+4*w) (η : genericPoint X ∈ U)
    (eqn : g = h^2*(X.presheaf.germ U (genericPoint X) η).hom u.val) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ HasSquareChart g V := by
  have opens : U ≤ X.basicOpen s ⊔ X.basicOpen (2:Γ(X,U)) := calc
    U = X.basicOpen u.val := (X.basicOpen_of_isUnit u.isUnit).symm
    _ = X.basicOpen (s^2+4*w) := by rw [equal]
    _ ≤ _ := (X.basicOpen_add_le _ _).trans (sup_le_sup
      (le_of_eq (X.basicOpen_pow s (by decide : 0 < 2)))
      (by rw [show (4:Γ(X,U)) = 2^2 by ring, X.basicOpen_mul, X.basicOpen_pow _ (by decide : 0 < 2)]
          exact inf_le_left))
  have refineAt (z : Γ(X,U)) (here : x ∈ X.basicOpen z) (which : z=s ∨ z=2) :
      ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ HasSquareChart g V := by
    let W := X.basicOpen z
    let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le z)).op).hom
    let u' := Units.map ρ.toMonoidHom u
    have η' : genericPoint X ∈ W := (genericPoint_specializes x).mem_open W.isOpen here
    let germ := (X.presheaf.germ W (genericPoint X) η').hom
    have rz : IsUnit (ρ z) := X.toLocallyRingedSpace.toRingedSpace.isUnit_res_basicOpen z
    have inverted : IsUnit (ρ s) ∨ IsUnit (2:Γ(X,W)) := by
      rcases which with rfl | rfl
      · exact Or.inl rz
      · exact Or.inr (by simpa only [map_ofNat] using rz)
    have heal : u'.val = (ρ s)^2+4*(ρ w) := by
      change ρ u.val = _
      rw [equal, map_add, map_pow, map_mul, map_ofNat]
    obtain ⟨a,v,hv,ev⟩ := unit_square_factor_on_basic_opens u' (ρ s) (ρ w) heal inverted
    refine ⟨⟨W,affine.basicOpen z⟩,here,η', h * germ a.val,
      mul_ne_zero hn (a.isUnit.map germ).ne_zero, v,hv,?_⟩
    have original : germ u'.val = (X.presheaf.germ U (genericPoint X) η).hom u.val :=
      X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le z)) (genericPoint X) η' _
    change g = (h*germ a.val)^2*germ (1+4*v)
    rw [eqn, ← original, ev, map_mul, map_pow]
    ring
  rcases opens hx with hs | ht
  · exact refineAt s hs (Or.inl rfl)
  · exact refineAt 2 ht (Or.inr rfl)

end OggCES.DyadicCover
