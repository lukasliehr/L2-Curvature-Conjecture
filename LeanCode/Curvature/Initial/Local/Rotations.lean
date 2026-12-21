import Curvature.Initial.Local.Rotation.Frame

/-!
# Rotation covers for directional parameters

Definition 44.4 (`st:initial-local:rotations`). Smoothness is tested
entrywise in every hemisphere coordinate system. The same six formulas
give a smaller cover with extensions past the closures as used by
Definition 45.1(A2) (`st:initial-cont:setting`).
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Local
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open RicciCoordinates (Mat)
open Sobolev (axis)

namespace Rotation

def chartDomain (c : Index) (U : Set Sphere) : Set Plane :=
  ball 0 1 ∩ inverse c ⁻¹' (Subtype.val '' U)

theorem open_chartDomain (c : Index) {U : Set Sphere} (hu : IsOpen U) :
    IsOpen (chartDomain c U) := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hu
  have he : chartDomain c (Subtype.val ⁻¹' O) = ball 0 1 ∩ inverse c ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨hy,w,hw,he⟩
      exact ⟨hy,show inverse c y ∈ O from he ▸ (show w.val ∈ O from hw)⟩
    · rintro ⟨hy,hw⟩
      obtain ⟨w,_,he⟩ := inverse_mem c hy
      exact ⟨hy,w,show w.val ∈ O from he.symm ▸ (show inverse c y ∈ O from hw),he⟩
  rw [he]
  exact (inverse_smooth c).continuousOn.isOpen_inter_preimage isOpen_ball hO

def Smooth (U : Set Sphere) (Q : Ambient → Mat 3) : Prop :=
  ∀ c : Index, ∀ i j, ContDiffOn ℝ ∞ (fun y => Q (inverse c y) i j) (chartDomain c U)

def Valid (U : Set Sphere) (Q : Ambient → Mat 3) : Prop :=
  ∀ w ∈ U, (Q w.val)ᵀ * Q w.val = 1 ∧ (Q w.val).det = 1 ∧
    euclideanOperator (Q w.val) (axis 2) = w.val

theorem smooth_frame {c : Index} {U : Set Sphere} (hu : U ⊆ patch 0 c) : Smooth U (frame c) := by
  intro d i k y hy
  obtain ⟨w,hw,he⟩ := hy.2
  have hp := positive (hu hw)
  rw [he] at hp
  exact (frame_smooth hp i k).comp_contDiffWithinAt y
    ((inverse_smooth d).mono inter_subset_left y hy)

end Rotation

structure RotationCover (ι : Type*) [Fintype ι] [Nonempty ι] where
  U : ι → Set Sphere
  Q : ι → Ambient → Mat 3
  open_set : ∀ i, IsOpen (U i)
  cover : ∀ w, ∃ i, w ∈ U i
  valid : ∀ i, Rotation.Valid (U i) (Q i)
  smooth : ∀ i, Rotation.Smooth (U i) (Q i)

namespace RotationCover
open Rotation

def Extended {ι : Type*} [Fintype ι] [Nonempty ι] (C : RotationCover ι) : Prop :=
  ∀ i, ∃ (c : Index) (V : Set Sphere), IsOpen V ∧ closure (C.U i) ⊆ V ∧ V ⊆ patch 0 c ∧
    Valid V (C.Q i) ∧ Smooth V (C.Q i)

def hemispheres (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/2)) : RotationCover Index where
  U := patch r
  Q := frame
  open_set := open_patch r
  cover := Rotation.cover hr.2
  valid _ _ hw := frame_spec (lt_of_le_of_lt hr.1 hw)
  smooth _ := smooth_frame fun _ hw => lt_of_le_of_lt hr.1 hw

def full : RotationCover Index := hemispheres 0 (by constructor <;> norm_num)

def small : RotationCover Index := hemispheres (1/2) (by constructor <;> norm_num)

theorem small_extended : small.Extended :=
  fun i => ⟨i,patch 0 i,open_patch 0 i,narrow i,Subset.rfl,
    fun _ hw => frame_spec hw,smooth_frame Subset.rfl⟩

theorem vertical {ι : Type*} [Fintype ι] [Nonempty ι] (C : RotationCover ι)
    {i : ι} {w : Sphere} (hw : w ∈ C.U i) (y : Plane) (z : ℝ) :
    ⟪euclideanOperator (C.Q i w.val) (Parabolic.Graph.point y z),w.val⟫ = z :=
  height_axis (C.valid i w hw).1 (C.valid i w hw).2.2 y z

end RotationCover

theorem Rotation.exists_matrix (w : Sphere) :
    ∃ Q : Mat 3, Qᵀ * Q = 1 ∧ euclideanOperator Q (axis 2) = w.val := by
  obtain ⟨i,hi⟩ := RotationCover.full.cover w
  obtain ⟨hQ,_,he⟩ := RotationCover.full.valid i w hi
  exact ⟨_,hQ,he⟩
end Curvature.Initial.Local
