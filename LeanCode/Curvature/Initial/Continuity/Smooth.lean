import Curvature.Initial.Continuity.Geometry
import Curvature.Initial.Continuity.Image

/-!
# Smooth fields through both ends of a graph

Definition 45.1(A3), `st:initial-cont:setting`. Agreement with a
pullback on the closed prefix suffices to compare derivatives if
the prefix has positive length. The regularity assertions themselves
use the full supplied parent and include singleton prefixes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Prefix
open Parabolic.Graph
open RicciCoordinates (coord form_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {f dt : Label → ℝ} {w : Label} {g : Field} (h : Prefix b f dt)

theorem cartesian_eq (hw : w ∈ box b) (v : Ambient) {U : Ambient → E} {V : Label → E}
    (hu : DifferentiableAt ℝ U (Φ f w)) (hv : EqOn V (U ∘ Φ f) (box b))
    (hb : -2 < b) (hV : DifferentiableWithinAt ℝ V (box h.cap) w) :
    cartesian h.cap f dt V v w = fderiv ℝ U (Φ f w) v := by
  have hd := (h.graph_smooth.differentiableOn (by simp) _ (box_mono h.le_cap hw)).hasFDerivWithinAt
  have he := (hV.hasFDerivWithinAt.mono (box_mono h.le_cap)).fderivWithin (box_unique hb w hw)
  have he' := ((hu.hasFDerivAt.comp_hasFDerivWithinAt w hd).mono (box_mono h.le_cap)).fderivWithin
    (box_unique hb w hw)
  rw [cartesian,← he,fderivWithin_congr hv (hv hw),he',ContinuousLinearMap.comp_apply,
    h.inverse_direction hw]

variable (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
include hg hp

theorem smooth_inverse : ContDiffOn ℝ ∞ (fun w => (g (Φ f w))⁻¹) (box h.cap) :=
  (inverse_smooth hg hp).comp_contDiffOn h.graph_smooth

theorem smooth_raised : ContDiffOn ℝ ∞ (raised g f) (box h.cap) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ ∞ (fun w => ∑ j, (g (Φ f w))⁻¹ i j * q (slope f w) j) (box h.cap)
  exact ContDiffOn.sum fun j _ =>
    ((coord i j).contDiff.comp_contDiffOn (h.smooth_inverse hg hp)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn h.smooth_q)

theorem smooth_weight : ContDiffOn ℝ ∞ (weight g f) (box h.cap) := by
  have hh : ContDiffOn ℝ ∞ (fun w => squareWeight g f w) (box h.cap) := by
    simp only [squareWeight,form_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((coord i j).contDiff.comp_contDiffOn (h.smooth_inverse hg hp)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h.smooth_q).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn h.smooth_q))
  exact hh.sqrt fun _ _ => (form_positive (hp _).inv (q_ne _)).ne'

theorem smooth_normal : ContDiffOn ℝ ∞ (Parabolic.Graph.normal g f) (box h.cap) :=
  ((h.smooth_weight hg hp).inv fun _ _ => (W_pos (hp _) _).ne').smul (h.smooth_raised hg hp)

theorem smooth_a : ContDiffOn ℝ ∞ (a g f dt) (box h.cap) :=
  h.smooth_dt.div (h.smooth_weight hg hp) fun _ _ => (W_pos (hp _) _).ne'

end Curvature.Initial.Continuity.Prefix
