module
public import OggCES.CDTPolygonFold
public import OggCES.CDTSchwarzRadialInverse
public import Mathlib.Topology.Maps.Proper.Basic

/-! Finite closed angular cells and transport of the specified inverse germ
under rotations and complex conjugation. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set Metric Filter Function
open scoped ComplexConjugate Topology

def angularMap (a : ℂ) (b : Bool) (z : ℂ) := a*oriented b z
def angularBack (a : ℂ) (b : Bool) (z : ℂ) := oriented b (z/a)

theorem angular_left {a : ℂ} (na : a≠0) (b : Bool) (z : ℂ) :
    angularBack a b (angularMap a b z)=z := by
  cases b <;> simp [angularBack,angularMap,oriented,na]
theorem angular_right {a : ℂ} (na : a≠0) (b : Bool) (z : ℂ) :
    angularMap a b (angularBack a b z)=z := by
  cases b <;> simp [angularBack,angularMap,oriented] <;> field_simp
theorem angularBack_continuous (a : ℂ) (b : Bool) : Continuous (angularBack a b) := by
  cases b
  · exact continuous_id.div_const a
  · exact continuous_conj.comp (continuous_id.div_const a)
theorem norm_angularMap {a : ℂ} (ha : ‖a‖=1) (b : Bool) (z : ℂ) : ‖angularMap a b z‖=‖z‖ := by
  cases b <;> simp [angularMap,oriented,ha]

private theorem periodic_vertex {N : ℕ} (hn : 0<N) : Periodic (vertexTurn N) (N:ℤ) := by
  intro k
  have angle : 2*((k+(N:ℤ):ℤ):ℝ)*polygonAngle N=2*(k:ℝ)*polygonAngle N+2*Real.pi := by
    unfold polygonAngle; push_cast; field_simp
  unfold vertexTurn; rw [angle,circlePoint_add]
  have turn : circlePoint (2*Real.pi)=1 := by
    simp only [circlePoint,ofReal_mul,ofReal_ofNat,Complex.exp_two_pi_mul_I]
  rw [turn,mul_one]

theorem finite_vertex {N : ℕ} (hn : 0<N) (k : ℤ) : ∃ i : Fin N, vertexTurn N (i:ℕ)=vertexTurn N k := by
  have np : (0:ℤ)<N := by exact_mod_cast hn
  let j := k%(N:ℤ)
  have h0 : 0≤j := Int.emod_nonneg k np.ne'
  have h1 : j<N := Int.emod_lt_of_pos k np
  let i : Fin N := ⟨j.toNat,by omega⟩
  refine ⟨i,?_⟩
  rw [show ((i:ℕ):ℤ)=j by dsimp [i]; omega]
  have e := ((periodic_vertex hn).int_mul (k/(N:ℤ))) j
  have val : j+(k/(N:ℤ))*(N:ℤ)=k := by rw [mul_comm]; exact Int.emod_add_mul_ediv ..
  simpa only [Int.cast_id,val] using e.symm

abbrev SectorIndex (N : ℕ) := Fin N × Bool
def sectorPhase {N : ℕ} (i : SectorIndex N) := vertexTurn N (i.1:ℕ)
def angularCell {N : ℕ} (i : SectorIndex N) : Set ℂ :=
  {w | ∃ s∈Icc 0 (polygonAngle N), w=angularMap (sectorPhase i) i.2 (radial ‖w‖ s)}

theorem angularCell_closed {N : ℕ} (i : SectorIndex N) : IsClosed (angularCell i) := by
  let K := Icc (0:ℝ) (polygonAngle N)
  let S := {p : ℂ × K | p.1=angularMap (sectorPhase i) i.2 (radial ‖p.1‖ p.2.val)}
  have closed : IsClosed S := by
    unfold S
    apply isClosed_eq continuous_fst
    rcases i with ⟨j,b⟩
    cases b <;> simp only [angularMap,radial,circlePoint,oriented,ite_false,ite_true,Bool.false_eq_true] <;> fun_prop
  have eqn : Prod.fst '' S = angularCell i := by
    ext z
    constructor
    · rintro ⟨⟨w,s⟩,e,rfl⟩
      exact ⟨s.val,s.property,e⟩
    · rintro ⟨s,hs,e⟩
      exact ⟨(z,⟨s,hs⟩),e,rfl⟩
  rw [← eqn]
  exact isClosedMap_fst_of_compactSpace S closed

theorem exists_angularCell {N : ℕ} (hn : 0<N) (w : ℂ) : ∃ i : SectorIndex N, w∈angularCell i := by
  obtain ⟨k,s,p,q,_,e⟩ := fold_into_sector hn w
  obtain ⟨j,ej⟩ := finite_vertex hn k
  rcases e with e|e
  · exact ⟨(j,false),s,⟨p,q⟩,by change w=vertexTurn N (j:ℕ)*_; rw [ej]; exact e⟩
  · exact ⟨(j,true),s,⟨p,q⟩,by change w=vertexTurn N (j:ℕ)*_; rw [ej]; exact e⟩

theorem core_angularBack {N : ℕ} (h : 2≤N) (i : SectorIndex N) {w : ℂ}
    (hw : (regularMirrors (2*N) (by omega)).Core w) :
    (regularMirrors (2*N) (by omega)).Core (angularBack (sectorPhase i) i.2 w) := by
  let m := 2*N
  let k : ℤ := (i.1:ℕ)
  let a := sectorPhase i
  let v := angularBack a i.2 w
  have na : a≠0 := Complex.exp_ne_zero _
  have vt : a=vertexTurn (2*N) (2*k) := by
    unfold a sectorPhase vertexTurn; congr 1
    unfold polygonAngle; dsimp only [k]; push_cast; field_simp
  have rep := angular_right na i.2 w
  change a*oriented i.2 v=w at rep
  have core := (core_rotate (show 3≤2*N by omega) (2*k) (oriented i.2 v)).mp (vt ▸ rep.symm ▸ hw)
  change (regularMirrors (2*N) _).Core v
  cases e : i.2
  · simpa only [oriented,e,ite_false,Bool.false_eq_true] using core
  · exact (core_conj _ _).mp (by simpa only [oriented,e,ite_true] using core)

theorem cell_back_triangle {N : ℕ} (h : 2≤N) (i : SectorIndex N) {w : ℂ} (sm : ‖w‖<1)
    (core : (regularMirrors (2*N) (by omega)).Core w) (mem : w∈angularCell i) :
    angularBack (sectorPhase i) i.2 w∈closure (openTriangle N) := by
  obtain ⟨s,hs,rep⟩ := mem
  have na : sectorPhase i≠0 := Complex.exp_ne_zero _
  have v := (congrArg (angularBack (sectorPhase i) i.2) rep).trans (angular_left na _ _)
  have vc := core_angularBack h i core
  rw [v] at vc ⊢
  exact polar_triangle_closure h (norm_nonneg _) sm hs.1 hs.2 (le_of_not_gt (vc ⟨0,by omega⟩))

def polygonInverse (N : ℕ) (h : 2≤N) := foldedInverse (show 0<N by omega) (closedInverse N)

theorem polygonInverse_cell {N : ℕ} (h : 2≤N) (i : SectorIndex N) {w : ℂ} (nz : w≠0)
    (sm : ‖w‖<1) (mem : w∈angularCell i) :
    polygonInverse N h w=angularMap (sectorPhase i) i.2 (closedInverse N (angularBack (sectorPhase i) i.2 w)) := by
  obtain ⟨s,hs,rep⟩ := mem
  have na : sectorPhase i≠0 := Complex.exp_ne_zero _
  have v := (congrArg (angularBack (sectorPhase i) i.2) rep).trans (angular_left na _ _)
  rw [v]
  let c : AngularChoice N w := ⟨s,hs,sectorPhase i,circlePoint_full_turn (by omega) _,i.2,rep⟩
  apply foldedInverse_value (c:=c) _ nz
  intro t ht
  have real := closedInverse_radial_ratio h (norm_pos_iff.mpr nz) sm
  rcases ht with rfl|rfl
  · simpa [radial,circlePoint] using real.1
  · simpa only [radial,mul_comm (‖w‖:ℂ)] using real.2

end OggCES.CDT.Schwarz

