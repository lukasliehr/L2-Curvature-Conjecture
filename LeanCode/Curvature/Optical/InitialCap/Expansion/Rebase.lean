import Curvature.Optical.InitialCap.CapDefects
import Curvature.Optical.InitialCap.Affine

/-!
# Levels as graphs in every orthonormal basis

For Lemma `st:fd096-3:expansion`. A level that is a graph in one ordered orthonormal basis of the
plane orthogonal to the direction is a graph in all of them, in either orientation. For inputs of
small size every level of the phase is such a graph.
-/

open Set Matrix
open scoped ENNReal ContDiff RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed flat)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v)

include S in
/-- A section written over another ordered orthonormal basis of the same plane. -/
theorem rebase {Q : Mat 3} (ho : Qᵀ * Q = 1) (hv : euclideanOperator Q (axis 2) = w.val) :
    ∃ T : Section u w v, T.Q = Q := by
  have hm (y : Plane) : EntireGraph.base Q y ∈ planeAt w := by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_comm,
      ← hv]
    exact (show EntireGraph.base Q y ∈ {x | ⟪x,euclideanOperator Q (axis 2)⟫ = 0} by
      rw [← EntireGraph.base_range ho]; exact ⟨y,rfl⟩)
  let H : Plane →L[ℝ] planeAt w := ((euclideanOperator Q).comp
    (Parabolic.Graph.pointMap.comp (ContinuousLinearMap.inl ℝ Plane ℝ))).codRestrict _ hm
  let R (y : Plane) : Plane := S.L.symm (H y)
  have hR : ContDiff ℝ ∞ R := S.L.symm.contDiff.comp H.contDiff
  have hx (y : Plane) : EntireGraph.F Q (S.f ∘ R) y = S.X (R y) := by
    rw [S.X_eq,EntireGraph.graph_eq,hv]
    change _ = (S.L (S.L.symm (H y))).val + _
    rw [S.L.apply_symm_apply]
    rfl
  have hs (z : Plane) : ∃ y, R y = z := by
    have hz : (S.L z).val ∈ range (EntireGraph.base Q) := by
      rw [EntireGraph.base_range ho,hv]
      change ⟪(S.L z).val,w.val⟫ = 0
      rw [real_inner_comm,plane_inner]
    obtain ⟨y,hy⟩ := hz
    refine ⟨y,?_⟩
    have he : H y = S.L z := Subtype.ext hy
    change S.L.symm (H y) = z
    rw [he,S.L.symm_apply_apply]
  refine ⟨⟨Q,ho,hv,S.f ∘ R,S.smooth.comp hR,?_,S.regular⟩,rfl⟩
  rw [← S.level]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨R y,(hx y).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := hs z
    exact ⟨y,hx y⟩

end Section

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Every level of the phase of a small input is an entire graph. -/
theorem level_exists (P : Choices p) : ∃ δ : ℝ, 0 < δ ∧ ∀ (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame), D.d.η.toReal ≤ δ →
      ∀ w v, Nonempty (Section (P.U D hs B) w v) := by
  obtain ⟨ηg,_,_,hη,_,_,h⟩ := cap_defects P
  refine ⟨ηg,hη.1,fun D hs B hd w v => ?_⟩
  have hn : ContDiff ℝ ∞ (fun _ : Ambient => (1:ℝ)) := contDiff_const
  rcases (ENNReal.toReal_nonneg : 0 ≤ D.d.η.toReal).eq_or_lt with hz | hz
  · have hu : P.U D hs B = flat := (slice_affine P D hs B hz.symm hn fun _ => one_pos).u
    rw [hu]
    exact ⟨affineSection w v (B.orthogonal w) (B.last w)⟩
  · exact (h D hs B hn (fun _ => one_pos) hz hd).level w v

end Curvature.Optical.InitialCap
