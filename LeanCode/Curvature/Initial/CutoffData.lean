import Curvature.Initial.CutoffData.Overlap

/-!
# Normalized strip and Cartesian cutoff

Definition `st:fm057-2:cutoff-data`. Once the selected height
extends through time two, the Cartesian cutoff on its partial
chart agrees with the cutoff of the full angular strip phase.
This identification uses only equality of the heights on the
closed interval, including both caps.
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

open Continuity (box)
namespace Chart
variable {D : Datum p} {w : Sphere}
variable (G : Chart D w) (F : Phase)
    (ht : ((2:ℝ) : WithTop ℝ) < G.T)
    (hQ : G.Q = F.Q w) (hf : EqOn G.f (F.f w) (box 2))

include ht hQ hf

theorem full :
    G.S = F.S w ∧ EqOn G.u (fun x => F.u (x,w)) G.S := by
  have he : EqOn G.X (F.X w) (box 2) := by
    intro z hz
    rw [X,Phase.X,hQ,Φ,Φ,hf hz]
  have hbox : Parabolic.Graph.strip G.levels = box 2 := by rw [G.levels_eq ht]
  refine ⟨?_,?_⟩
  · rw [S,hbox]
    exact Set.image_congr he
  rintro _ ⟨z,hz,rfl⟩
  have hz' : z ∈ box 2 := hbox ▸ hz
  exact (G.u_X hz.1).trans ((congrArg (fun x => F.u (x,w)) (he hz')).trans
    (F.u_X w hz')).symm

theorem full_U (a : Spatial) : G.U a = fun x => CutoffData.U a F (x,w) := by
  obtain ⟨hS,hu⟩ := G.full F ht hQ hf
  have hs : interior G.S = F.inside w := by rw [hS,interior_eq]
  funext x
  by_cases hx : x ∈ interior G.S
  · rw [G.U_inside a hx,CutoffData.U_inside a F (hs ▸ hx),R,CutoffData.R]
    exact congrArg (fun t => ⟪x,w.val⟫ + a.φ x * (t - ⟪x,w.val⟫)) (hu (interior_subset hx))
  · rw [G.U_outside a hx,CutoffData.U_outside a F (hs ▸ hx)]

end Chart
end Curvature.Initial.CutoffData
