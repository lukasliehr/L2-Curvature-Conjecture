import Curvature.Initial.CutoffData.Chart

/-!
# Independence of basis and preparation certificate

The incoming height is unique for fixed axes. For two charts
representing the same direction, restrict the common extended
phase to its inverse image of [-2,2]. This removes the lower
affine extension and respects an unattained upper endpoint.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CutoffData
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase Types Direction AngularEstimates)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A}
open Continuity (Incoming Prepared times box)
open Continuity.Transport (transpose_left transpose_right)
open Parabolic.Graph (strip phase vertical)
open Parabolic.Continuation (domain)
open Sobolev (axis)
open Local (rotate)
open RicciCoordinates (Mat)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace Chart
variable {D : Datum p} {w : Sphere}
variable (G H : Chart D w)

theorem mem_iff (x : Ambient) :
    x ∈ G.S ↔ x ∈ Strip.Charts.physicalDomain G.Q G.T G.f ∧ G.u x ∈ times 2 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨?_,(G.u_X hz.1).symm ▸ hz.1.2⟩
    change euclideanOperator G.Qᵀ (euclideanOperator G.Q (Φ G.f z)) ∈ Strip.Charts.whole G.T G.f
    rw [transpose_left G.orthogonal]
    exact Or.inl ⟨z,⟨hz.1.1,trivial⟩,rfl⟩
  rintro ⟨hx,ht⟩
  let y := euclideanOperator G.Qᵀ x
  have hv : ¬ vertical y < -2 := by
    intro hy
    have hu : G.u x = vertical y := if_pos hy
    exact hy.not_ge (hu ▸ ht.1)
  have hy : y ∈ Parabolic.Graph.image (domain (-2) G.T) G.f :=
    Or.resolve_right hx hv
  obtain ⟨z,hz,hzy⟩ := hy
  have hX : G.X z = x := by rw [X,hzy]; exact transpose_right G.orthogonal x
  have hu : G.u x = z.1 := by
    rw [u,Strip.Charts.physical,Function.comp_apply,Strip.Charts.phase,
      Continuity.Transport.extended,if_neg hv]
    change phase 0 _ G.f y = _
    rw [← hzy]
    exact (G.graph.solution.regular.time.phase_apply
      (fun _ hw => G.graph.speed _ hw.1 _) 0 hz).trans (zero_add _)
  exact ⟨z,⟨⟨hz.1,hu ▸ ht⟩,trivial⟩,hX⟩

theorem overlap : G.T = H.T ∧ G.S = H.S ∧ EqOn G.u H.u G.S := by
  obtain ⟨ht,hd,hu⟩ := Strip.Charts.overlap H.prepared.local_data H.orthogonal G.orthogonal
    (G.last.trans H.last.symm) H.graph G.graph
  refine ⟨ht.symm,?_,fun x hx => hu (G.mem_iff x |>.mp hx).1⟩
  ext x
  rw [G.mem_iff,H.mem_iff,← hd]
  exact and_congr_right (fun hx => by rw [show G.u x = H.u x from hu hx])

theorem height_eq (hQ : G.Q = H.Q) :
    EqOn G.f H.f (strip (domain (-2) G.T)) := by
  have he := (G.overlap H).1
  rcases G with ⟨_,hg,Q,hgQ,_,T,ug⟩
  rcases H with ⟨_,_,P,_,_,V,uh⟩
  change Q = P at hQ
  change T = V at he
  subst P V
  have hh := Local.Maximal.unique ug (Continuity.Rotation.prepared
    hgQ hg.local_data) uh
  rw [min_self] at hh
  exact hh

theorem U_eq (a : Spatial) : G.U a = H.U a := by
  obtain ⟨_,hs,hu⟩ := G.overlap H
  funext x
  by_cases hx : x ∈ interior G.S
  · rw [G.U_inside a hx,H.U_inside a (hs ▸ hx),R,R,hu (interior_subset hx)]
  · rw [G.U_outside a hx,H.U_outside a (hs ▸ hx)]

end Chart
end Curvature.Initial.CutoffData
