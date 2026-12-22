import Curvature.Initial.CutoffData.Basic
import Curvature.Initial.ForcedStrip.Phase.Joint

/-!
# Cartesian cutoff of the graph inverse

For `st:fm057-2:cutoff-data`, use the affine phase off the
interior, even when the spatial cutoff does not yet fit inside
the strip. The formula without an indicator is valid once the
uniform interior margin has been established.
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

open Parabolic.Graph (point pointMap)

def splice (a : Spatial) (w : Sphere) (V : Set Ambient) (u : Ambient → ℝ) (x : Ambient) :=
  ⟪x,w.val⟫ + V.indicator (fun y => a.φ y * (u y - ⟪y,w.val⟫)) x

variable (a : Spatial) {V : Set Ambient} {u : Ambient → ℝ} {w : Sphere} {x : Ambient}

theorem splice_in (hx : x ∈ V) :
    splice a w V u x = ⟪x,w.val⟫ + a.φ x * (u x - ⟪x,w.val⟫) := by
  rw [splice,indicator_of_mem hx]

theorem splice_out (hx : x ∉ V) : splice a w V u x = ⟪x,w.val⟫ := by
  rw [splice,indicator_of_notMem hx,add_zero]

theorem splice_exterior (hx : 3/2 ≤ ‖x‖) : splice a w V u x = ⟪x,w.val⟫ := by
  by_cases h : x ∈ V
  · rw [splice_in a h,a.zero x hx,zero_mul,add_zero]
  · exact splice_out a h

theorem splice_ball (h : ball (0:Ambient) (7/4) ⊆ V) (x : Ambient) :
    splice a w V u x = ⟪x,w.val⟫ + a.φ x * (u x - ⟪x,w.val⟫) := by
  by_cases hx : 3/2 ≤ ‖x‖
  · rw [splice_exterior a hx,a.zero x hx,zero_mul,add_zero]
  · exact splice_in a (h (mem_ball_zero_iff.mpr (by linarith)))

variable (F : Phase)

theorem interior_eq (w : Sphere) : interior (F.S w) = F.inside w := by
  refine Subset.antisymm ?_ (interior_maximal (fun _ hx => hx.1) (F.open_inside w))
  intro x hx
  let y := F.foot w x
  let l := fun t => euclideanOperator (F.Q w) (point y t)
  have hc : Continuous l :=
    (euclideanOperator (F.Q w)).continuous.comp (pointMap.continuous.comp
      (continuous_const.prodMk continuous_id))
  have he : l ⟪x,w.val⟫ = x := by
    rw [← F.height w x]
    exact EntireGraph.project (F.orthogonal w) x
  have hm : MapsTo l (l ⁻¹' F.S w) (F.S w) := fun _ h => h
  have hz : l ⁻¹' F.S w ⊆ Icc (-2:ℝ) (F.f w (2,y)) := by
    intro t ht
    have hh := (F.region w _).mp (hm ht)
    have h₁ : ⟪l t,w.val⟫ = t := Local.height_axis (F.orthogonal w) (F.last w) y t
    have h₂ : F.foot w (l t) = y := EntireGraph.foot_right (F.orthogonal w) y t
    rwa [h₁,h₂] at hh
  have h : ⟪x,w.val⟫ ∈ interior (Icc (-2:ℝ) (F.f w (2,y))) :=
    interior_mono hz (mem_interior_iff_mem_nhds.mpr
      (hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (he.symm ▸ hx))))
  rw [interior_Icc] at h
  exact (F.inside_iff w x).mpr h

def R (F : Phase) (z : Ambient × Sphere) := F.u z - ⟪z.1,z.2.val⟫

def U (a : Spatial) (F : Phase) (z : Ambient × Sphere) :=
  splice a z.2 (F.inside z.2) (fun y => F.u (y,z.2)) z.1

theorem U_inside (hx : x ∈ F.inside w) :
    U a F (x,w) = ⟪x,w.val⟫ + a.φ x * R F (x,w) :=
  splice_in a hx

theorem U_outside (hx : x ∉ F.inside w) : U a F (x,w) = ⟪x,w.val⟫ :=
  splice_out a hx

theorem U_exterior (hx : 3/2 ≤ ‖x‖) : U a F (x,w) = ⟪x,w.val⟫ :=
  splice_exterior a hx

theorem U_formula (h : ball (0:Ambient) (7/4) ⊆ F.inside w) (x : Ambient) :
    U a F (x,w) = ⟪x,w.val⟫ + a.φ x * R F (x,w) :=
  splice_ball a h x

theorem U_core (h : ball (0:Ambient) (7/4) ⊆ F.inside w) (hx : ‖x‖ ≤ 5/4) :
    U a F (x,w) = F.u (x,w) := by
  rw [U_formula a F h,a.one x hx,one_mul,R]
  exact add_sub_cancel ..

end Curvature.Initial.CutoffData
