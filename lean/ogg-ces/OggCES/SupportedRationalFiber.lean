import OggCES.SupportedLeadingProjection

/-! Descent of a supported Kummer class to the actual rational arithmetic
fixed field, using the intrinsic leading coefficient on the saturated layer. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
open Function CongruenceSubgroup KummerGalois
open scoped MatrixGroups KummerGalois
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

private theorem conjugate_quotient {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G) :
    φ a * φ b * (φ a)⁻¹ = φ (a * b * a⁻¹) := by rw [map_mul, map_mul, map_inv]

private theorem all_of_onto {A B : Type*} (f : A → B) (onto : Surjective f)
    {P : B → Prop} (all : ∀ a, P (f a)) (b : B) : P b := by
  obtain ⟨a, rfl⟩ := onto b
  exact all a

private theorem stable_class {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E]
    (f : E →+* L) (n : ℕ) (g : E ≃ₐ[K] E) (s : Lˣ ≃* Lˣ)
    (x : Lˣ) (fix : s x = x) (cov : ∀ u : Eˣ, s (Units.map f.toMonoidHom u) =
      Units.map f.toMonoidHom (g • u)) (a : Units.ModPow E n)
    (ha : Units.ModPow.map f.toMonoidHom n a = ↑x) :
    Units.ModPow.map f.toMonoidHom n (g • a) = ↑x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff.mp ha
  apply Units.ModPow.mk_eq_mk_iff.mpr
  refine ⟨s w, ?_⟩
  change Units.map f.toMonoidHom (g • u) = x * (s w)^n
  rw [← cov, hw, map_mul, fix, map_pow]

theorem rational_fiber (S : FiniteArithmeticSupport) {M ℓ r : ℕ} (hm : 0 < M)
    (hp : ℓ.Prime) (large : 5 ≤ ℓ) (hr : r.Prime)
    (m : ℕ+) (dM : M ∣ (m:ℕ)) (dl : ℓ ∣ (m:ℕ)) (phase : orbitConstant (algebraicPhase m) ∈ S.field)
    (level : ∀ z : S.field, orbitIntoTower z.val ∈ principalFixed m)
    (inside : ∀ z : S.field, orbitConstant (orbitLead z.val) ∈ S.field)
    (x : S.fieldˣ) (fix : ∀ g ∈ descentSubgroup M r, orbitGeometric g x.val.val = x.val.val)
    (arith : ∀ σ, orbitGalois σ x.val.val = x.val.val)
    (trans : ∃ b : S.fieldˣ, Units.map (S.fullGeo ModularGroup.T).toMonoidHom x = x*b^ℓ)
    (leading : ∃ c : (S.E M)ˣ, S.leadL M inside x = c^ℓ) :
    ∃ v : (S.K hm)ˣ, ∃ h : S.fieldˣ, x =
      Units.map (algebraMap (S.E M) S.field).toMonoidHom
        (Units.map (algebraMap (S.K hm) (S.E M)).toMonoidHom v) * h^ℓ := by
  let _ := (S.geometric_galois M).1
  let _ := (S.geometric_galois M).2
  let _ := (S.arithmetic_galois hm).1
  let _ := (S.arithmetic_galois hm).2
  let i := Units.map (algebraMap (S.E M) S.field).toMonoidHom
  let φ := Units.ModPow.map (algebraMap (S.E M) S.field).toMonoidHom ℓ
  let π := S.quotient M
  let δ := S.arithmeticQuotient hm
  let ε := S.determinant hm m phase
  let H := ((descentSubgroup M r).comap (Gamma0 M).subtype).map π
  let τ (s : algebraicConstants ≃ₐ[ℚ] algebraicConstants) := Units.mapEquiv (S.absolute s).toMulEquiv
  have covariance (s : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (u : (S.E M)ˣ) :
      τ s (i u) = i (δ s • u) := rfl
  have fx (s : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : τ s x = x := Units.ext (Subtype.ext (arith s))
  have fixH (g : S.field ≃ₐ[S.E M] S.field) (hg : g ∈ H) : Units.map g.toMonoidHom x = x := by
    obtain ⟨q,hq,rfl⟩ := hg
    exact Units.ext (Subtype.ext (fix q.val hq))
  have gR (g : S.field ≃ₐ[S.E M] S.field) (z : S.fieldˣ) (hz : z^ℓ=1) :
      Units.map g.toMonoidHom z = z := by
    obtain ⟨q,rfl⟩ := S.surjective_quotient M g
    apply Units.ext; apply Subtype.ext
    change orbitGeometric q.val z.val.val = z.val.val
    have eqn := constant_of_rootOfUnity hp.pos (congrArg (fun t : S.fieldˣ ↦ t.val.val) hz)
    rw [← eqn,orbitGeometric_constant]
  have detect (χ : (S.field ≃ₐ[S.E M] S.field) →* S.fieldˣ)
      (torsion : ∀ q, χ q ^ ℓ = 1) (hH : ∀ q ∈ H, χ q = 1) : χ = 1 := by
    have h := character_trivial_on_descent_subgroup hm hr hp large
      (χ.comp π) (fun g ↦ torsion (π g)) (fun g hg ↦ hH _ ⟨g,⟨g.property,hg⟩,rfl⟩)
    apply MonoidHom.ext
    intro q
    obtain ⟨g,rfl⟩ := S.surjective_quotient M q
    exact DFunLike.congr_fun h g
  obtain ⟨σ,_,t,_,_,cycl,_,_,cov⟩ := exists_inner_fourth_power m dM hp large dl
  have inner (g : S.field ≃ₐ[S.E M] S.field) (z : S.fieldˣ) :
      τ σ (Units.map g.toMonoidHom z) =
        Units.map ((π t⁻¹)*g*(π t⁻¹)⁻¹).toMonoidHom (τ σ z) := by
    obtain ⟨q,rfl⟩ := S.surjective_quotient M g
    rw [conjugate_quotient]
    apply Units.ext; apply Subtype.ext
    change orbitGalois σ (orbitRightSlash q.val⁻¹ z.val.val) =
      orbitRightSlash ((t⁻¹*q*(t⁻¹)⁻¹).val)⁻¹ (orbitGalois σ z.val.val)
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc] using
      (cov q.val⁻¹).2 z.val.val (level (S.absolute σ z.val))
  have cy (z : S.fieldˣ) (hz : z^ℓ=1) : τ σ z=z^4 :=
    Units.ext (Subtype.ext (orbitGalois_rootOfUnity hp.pos σ cycl (congrArg (fun t : S.fieldˣ ↦ t.val.val) hz)))
  obtain ⟨b,y,eqn⟩ := S.real_geometric_factor hm hp large hr x fix arith trans
  have fiber : ∃ a, φ a = (x : Units.ModPow S.field ℓ) :=
    ⟨(b : Units.ModPow (S.E M) ℓ),(Units.ModPow.mk_eq_mk_iff.mpr ⟨y,eqn⟩).symm⟩
  have stable : ∀ (k : S.E M ≃ₐ[S.K hm] S.E M) (a : Units.ModPow (S.E M) ℓ),
      φ a = ↑x → φ (k • a) = ↑x :=
    all_of_onto δ (S.arithmetic_surjective hm)
      (P := fun k ↦ ∀ a, φ a = ↑x → φ (k • a) = ↑x)
      (fun s ↦ stable_class (algebraMap (S.E M) S.field) ℓ (δ s) (τ s) x (fx s) (covariance s))
  have inj := fixedField_powerClass_injective_of_characters (K := ↑(S.E M)) (L := ↑S.field) ℓ H detect gR
  have norm (u : (S.E M)ˣ) (hu : φ (u : Units.ModPow (S.E M) ℓ) = ↑x) :
      ∃ z : (S.E M)ˣ, S.leadE M inside u = z^ℓ := by
    obtain ⟨w,hw⟩ := Units.ModPow.mk_eq_mk_iff.mp hu
    obtain ⟨c,hc⟩ := leading
    refine ⟨c*S.leadL M inside w,?_⟩
    change S.leadL M inside (i u) = _
    change i u=x*w^ℓ at hw
    rw [hw,map_mul,map_pow,hc,mul_pow]
  have kernel : ∀ (k : S.E M ≃ₐ[S.K hm] S.E M), ε k = 1 →
      ∀ a, φ a = ↑x → k • a = a := by
    refine all_of_onto δ (S.arithmetic_surjective hm)
      (P := fun k ↦ ε k = 1 → ∀ a : Units.ModPow (S.E M) ℓ, φ a = ↑x → k • a = a) ?_
    intro s hk
    have det : levelDeterminant m s = 1 := (S.determinant_quotient hm m phase s).symm.trans hk
    apply kernel_fixes_fiber (K := ↑(S.K hm)) (E := ↑(S.E M)) (L := ↑S.field) H inj x fixH (δ s) (τ s) (fx s) (covariance s)
    · intro g hg z
      obtain ⟨q,_,rfl⟩ := hg
      exact Units.ext (Subtype.ext (S.determinant_one_slash m det level q.val z.val))
    · intro z hz
      exact Units.ext (Subtype.ext (determinant_one_root m (by omega : 1 < ℓ) dl det
        (congrArg (fun t : S.fieldˣ ↦ t.val.val) hz)))
  obtain ⟨g,hg⟩ := base_class_in_fiber (K := ↑(S.K hm)) (L := ↑(S.E M)) ℓ 3
    ((Nat.coprime_primes Nat.prime_three hp).2 (by omega)) φ (x : Units.ModPow S.field ℓ)
    fiber (δ σ) stable (scalar_on_kernel (K := ↑(S.K hm)) (E := ↑(S.E M)) (L := ↑S.field) (δ σ) (τ σ) (covariance σ) (π t⁻¹) inner gR cy)
    ε kernel (S.leadE M inside) (S.lead_idem M inside) (S.lead_equivariant inside hm)
    (S.lead_root M inside hp.pos) norm
  obtain ⟨z,hz⟩ := Units.ModPow.mk_eq_mk_iff.mp hg.symm
  exact ⟨g,z,hz⟩
end OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
