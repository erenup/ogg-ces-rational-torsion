import OggCES.DyadicPrimePowerInvolutions

/-! # Generating SL₂(ℤ/rᵉ) by integral transvections -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups

def upperShear {R : Type*} [CommRing R] (a : R) : SL(2,R) := ⟨!![1,a;0,1],by simp⟩
def lowerShear {R : Type*} [CommRing R] (a : R) : SL(2,R) := ⟨!![1,0;a,1],by simp⟩
private def diagUnit {R : Type*} [CommRing R] (u : Rˣ) : SL(2,R) := ⟨!![(u:R),0;0,(↑u⁻¹:R)],by simp⟩

private theorem product_entry {R : Type*} [CommRing R] (g h : SL(2,R)) (i j : Fin 2) :
    (g*h) i j=g i 0*h 0 j+g i 1*h 1 j := by
  change (g.val*h.val) i j=_
  rw [Matrix.mul_apply,Fin.sum_univ_two]

private theorem diag_word {R : Type*} [CommRing R] (u : Rˣ) :
    diagUnit u = upperShear (u:R)*lowerShear (-(↑u⁻¹:R))*upperShear (u:R)*
      upperShear (-1)*lowerShear 1*upperShear (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [product_entry] <;> simp [diagUnit,upperShear,lowerShear]

private theorem pivot_cell {R : Type*} [CommRing R] (g : SL(2,R)) (u : Rˣ) (hu : (u:R)=g 0 0) :
    g=lowerShear (g 1 0*(↑u⁻¹:R))*diagUnit u*upperShear (g 0 1*(↑u⁻¹:R)) := by
  have det := (det_fin_two g.val).symm.trans g.property
  rw [← hu] at det
  have last : g 1 1=g 1 0*g 0 1*(↑u⁻¹:R)+(↑u⁻¹:R) := by
    calc
      _ = (↑u⁻¹:R)*((u:R)*g 1 1) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by linear_combination (↑u⁻¹:R)*det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [product_entry] <;> simp [diagUnit,upperShear,lowerShear,← hu,last,mul_assoc,mul_left_comm,mul_comm]

theorem local_shears_generate {r e : ℕ} [Fact r.Prime] (he : 0<e) (H : Subgroup SL(2,ZMod (r^e)))
    (upper : ∀ t, upperShear t∈H) (lower : ∀ t, lowerShear t∈H) : H=⊤ := by
  have cell (g : SL(2,ZMod (r^e))) (unit : IsUnit (g 0 0)) : g∈H := by
    rw [pivot_cell g unit.unit unit.unit_spec]
    apply H.mul_mem (H.mul_mem (lower _) _) (upper _)
    rw [diag_word]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (upper _) (lower _)) (upper _))
      (upper _)) (lower _)) (upper _)
  apply top_unique
  intro g _
  by_cases hu : IsUnit (g 0 0)
  · exact cell g hu
  let π := residueHom (p:=r) he
  have zero : π (g 0 0)=0 := not_ne_iff.mp (mt (residue_ne_zero_iff_unit he _).mp hu)
  have lo : IsUnit (g 1 0) := by
    apply (residue_ne_zero_iff_unit he _).mp
    intro h
    have det := congrArg π ((det_fin_two g.val).symm.trans g.property)
    simp only [map_sub,map_mul,map_one] at det
    change π (g 1 0)=0 at h
    rw [zero,h,zero_mul,mul_zero,sub_zero] at det
    exact zero_ne_one det
  let W : SL(2,ZMod (r^e)) := upperShear (-1)*lowerShear 1*upperShear (-1)
  have wh : W∈H := H.mul_mem (H.mul_mem (upper _) (lower _)) (upper _)
  have top : (W*g) 0 0= -g 1 0 := by
    simp only [W,product_entry]
    simp [upperShear,lowerShear]
  have inside := cell (W*g) (top ▸ lo.neg)
  exact (H.mul_mem_cancel_left wh).mp inside

end OggCES.J0.DyadicCohomology

