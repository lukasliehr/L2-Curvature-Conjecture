import Curvature.Initial.AngularDecay.Pull

/-!
# Comparing the two horizontal frames

Orthogonality and the common last column determine an isometry
on the horizontal plane. The computation does not require either
choice of frame to have positive orientation.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Matrix
open EntireGraph (foot base)
open Parabolic.Graph (pointMap point point_norm_sq)

namespace ArcChart

variable (B : ArcChart F w d)

def change : Plane →L[ℝ] Plane :=
  (Parabolic.Graph.horizontal ∘L euclideanOperator (B.Q 0)ᵀ) ∘L
    (euclideanOperator (F.Q w) ∘L pointMap) ∘L ContinuousLinearMap.inl ℝ Plane ℝ

theorem last_zero : euclideanOperator (B.Q 0) (axis 2) = w.val := by
  rw [B.last _ B.zero,d.arc_zero]

theorem change_base (y : Plane) :
    base (B.Q 0) (B.change y) = base (F.Q w) y := by
  have hh : base (F.Q w) y ∈ range (base (B.Q 0)) := by
    rw [EntireGraph.base_range (B.orthogonal _ B.zero),B.last_zero]
    exact Local.height_axis (F.orthogonal w) (F.last w) y 0
  obtain ⟨z,hz⟩ := hh
  change base (B.Q 0) (foot (B.Q 0) (base (F.Q w) y)) = _
  rw [← hz,base,base,EntireGraph.foot_right (B.orthogonal _ B.zero)]

theorem change_norm (y : Plane) : ‖B.change y‖ = ‖y‖ := by
  have hh := congrArg (fun x : Ambient => ‖x‖^2) (B.change_base y)
  simp only [base,Local.norm_map (B.orthogonal _ B.zero),Local.norm_map (F.orthogonal w),
    point_norm_sq,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

def align : Label →L[ℝ] Label :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).prod (B.change.comp (ContinuousLinearMap.snd ℝ ℝ Plane))

theorem align_inside {z : Label} (hz : z ∈ interior) : B.align z ∈ interior :=
  ⟨hz.1,trivial⟩

theorem align_X {z : Label} (hz : z ∈ interior) :
    B.X (atZero (B.align z)) = F.X w z := by
  let p := atZero (B.align z)
  have he : B.X p = euclideanOperator (F.Q w) (point z.2 (B.f p)) := by
    have hh := EntireGraph.graph_eq (B.Q 0) (fun _ => B.f p) (B.change z.2)
    rw [B.change_base,B.last_zero,← F.last w,
      ← EntireGraph.graph_eq (F.Q w) (fun _ => B.f p) z.2] at hh
    exact hh
  have hs : B.X p ∈ F.S w ∧ F.u (B.X p,w) = z.1 := by
    have hc := B.inverse p (B.mem (B.align_inside hz))
    change B.X p ∈ F.S (d.arc 0) ∧ F.u (B.X p,d.arc 0) = z.1 at hc
    rwa [d.arc_zero] at hc
  have hf : F.foot w (B.X p) = z.2 := by
    rw [he,Phase.foot,EntireGraph.foot_right (F.orthogonal w)]
  have hh := F.X_labels w hs.1
  rw [Phase.labels,hs.2,hf] at hh
  exact hh.symm

theorem cover {y : Ambient} (hy : y ∈ F.inside w) :
    ∃ p ∈ B.U, B.path p = (y,0) := by
  have hm : F.labels w y ∈ interior := ⟨hy.2,trivial⟩
  refine ⟨_,B.mem (B.align_inside hm),Prod.ext ?_ rfl⟩
  exact (B.align_X hm).trans (F.X_labels w hy.1)

end ArcChart
end Curvature.Initial.AngularDecay
