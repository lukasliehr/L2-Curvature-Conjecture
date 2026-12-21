import Curvature.Initial.ForcedStrip.Geometry.Frame
import Curvature.Initial.ForcedStrip.Phase.Drift
import Curvature.Parabolic.Graph.CoefficientMap.Directions

/-!
# The tangent space to a closed graph leaf

Definition 49.5(S3), `st:initial-angular:setting`. The two
orthonormalized graph columns span the ambient kernel of du.
The normal projection is intrinsic to that kernel. This remains
true on the two caps, using the supplied within differential.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Phase
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane point lift)
open RicciCoordinates (form form_symm)
open Continuity (times box)

variable (F : Phase) (w : Sphere) {x : Ambient} {s : ℝ} {y : Plane}

theorem foot_push (hs : s ∈ times 2) (y v : Plane) :
    F.foot w (F.push w s y v) = v := by
  change EntireGraph.foot (F.Q w)
    (fderiv ℝ (EntireGraph.F (F.Q w) (fun u => F.f w (s,u))) y v) = v
  rw [EntireGraph.tangent (F.slice w hs),Parabolic.Graph.lift_apply,
    EntireGraph.foot_right (F.orthogonal w)]

theorem vertical_multiple (u : Ambient) (hu : F.foot w u = 0) :
    u = EntireGraph.height (F.Q w) u • w.val := by
  have he := EntireGraph.project (F.orthogonal w) u
  change euclideanOperator (F.Q w) (point (F.foot w u) (EntireGraph.height (F.Q w) u)) = u at he
  have hp (z : ℝ) : point 0 z = z • point 0 1 := by
    change Parabolic.Graph.pointMap (0,z) = z • Parabolic.Graph.pointMap (0,1)
    rw [← map_smul]
    simp
  rw [hu,hp,Parabolic.Graph.Coefficient.point_last,map_smul] at he
  exact he.symm.trans (congrArg (EntireGraph.height (F.Q w) u • ·) (F.last w))

theorem push_foot (h : S2 F) (hx : x ∈ F.S w) (u : Ambient) (hu : F.du w x u = 0) :
    F.push w (F.u (x,w)) (F.foot w x) (F.foot w u) = u := by
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  rw [F.u_X w hz,F.foot_X]
  let r := u - F.push w s y (F.foot w u)
  have he : F.foot w r = 0 := by
    have hh : F.foot w r = F.foot w u - F.foot w (F.push w s y (F.foot w u)) :=
      map_sub (Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ) _ _
    rw [hh,F.foot_push w hz.1,sub_self]
  have hr : F.du w (F.X w (s,y)) r = 0 := by
    rw [show r = u - F.push w s y (F.foot w u) from rfl,map_sub,hu,F.push_du w h hz.1,sub_zero]
  have hh := F.vertical_multiple w r he
  rw [hh,map_smul,smul_eq_mul,h.vertical w hz] at hr
  have h₀ := (mul_eq_zero.mp hr).resolve_right (inv_ne_zero ((F.pre w).positive _ hz).ne')
  rw [h₀,zero_smul] at hh
  exact (sub_eq_zero.mp hh).symm

variable {g : Field} (hp : ∀ x, (g x).PosDef) (h : S2 F)
include hp h

theorem projection_fixed (hx : x ∈ F.S w) (u : Ambient) (hu : F.du w x u = 0) :
    F.projection g w x u = u := by
  rw [projection,N,form_symm (Matrix.isHermitian_iff_isSymm.mp (hp _).isHermitian),
    map_smul,_root_.smul_apply,smul_eq_mul,h.musical hp w hx,hu,mul_zero,zero_smul,sub_zero]

theorem projected_tangent (hx : x ∈ F.S w) (v : Ambient) :
    F.du w x (F.projection g w x v) = 0 := by
  rw [← h.musical hp w hx]
  have he := F.projected_unit hp w x v (h.unit hp w hx)
  rw [form_symm (Matrix.isHermitian_iff_isSymm.mp (hp _).isHermitian)] at he
  change form (g x) (F.a g w x • F.gradient g w x) _ = 0 at he
  rw [map_smul,_root_.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (h.a_pos hp w hx).ne'

theorem frame_basis (hx : x ∈ F.S w) :
    (∀ i, F.du w x (F.leafFrame g w x i) = 0) ∧
    (∀ i j, form (g x) (F.leafFrame g w x i) (F.leafFrame g w x j) = if i = j then 1 else 0) ∧
    ∀ v, F.du w x v = 0 → ∃ c : Plane, v = ∑ i, c i • F.leafFrame g w x i := by
  refine ⟨F.frame_du w g h hx,F.frame_pair hp w hx,fun v hv => ?_⟩
  have hs : F.u (x,w) ∈ times 2 := (F.labels_mem w hx).1
  obtain ⟨c,hc⟩ := F.frame_spans hp w hs (F.foot w x) (F.foot w v)
  have he : F.X w (F.u (x,w),F.foot w x) = x := F.X_labels w hx
  rw [he,F.push_foot w h hx v hv] at hc
  exact ⟨c,hc⟩

end Curvature.Initial.ForcedStrip.Phase
