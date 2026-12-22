import Curvature.Initial.HorizontalGraph.Fields
import Curvature.Initial.Continuity.GeometricRotation
import Curvature.Initial.LapseCoefficients.Tangent

/-!
# Derivatives in the original and rotated Cartesian frames

For `st:fd062-2:low`, an identification on the actual closed
prefix suffices for comparing ambient derivatives. Use the
inverse labels to obtain differentiability within the strip and
the uniqueness of the within differential to change time caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG

variable {z : Label} (hz : z ∈ box 2)

include H he

theorem labels_smooth : ContDiffOn ℝ (∞:ℕ∞ω) (F.labels w) (F.S w) :=
  (HorizontalGraph.smooth_u H he).prodMk (EntireGraph.foot_smooth _).contDiffOn

theorem dt_eq : EqOn (F.dt w) dt' (box 2) := by
  rintro ⟨s,y⟩ h
  have ha := (F.pre w).time.derivative s h.1 y
  have hb := H.prefix.time.derivative s h.1 y
  have hh : EqOn (fun t => F.f w (t,y)) (fun t => f' (t,y)) (times 2) :=
    fun t ht => he (show (t,y) ∈ box 2 from ⟨ht,trivial⟩)
  exact (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) s h.1).eq_deriv _
    (ha.congr (fun t ht => (hh ht).symm) (hh h.1).symm) hb

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Ambient → E} {B : Label → E}

theorem differentiable_pull (ha : ∀ t ∈ box 2, A (F.X w t) = B t)
    (hb : DifferentiableWithinAt ℝ B (box c') z) (hz : z ∈ box 2) :
    DifferentiableWithinAt ℝ A (F.S w) (F.X w z) := by
  have h₀ := F.mem w hz
  have hD := ((labels_smooth H he).differentiableOn (by simp) _ h₀)
  have hc : DifferentiableWithinAt ℝ B (box c') (F.labels w (F.X w z)) := by
    rwa [F.labels_X w hz]
  have hm : MapsTo (F.labels w) (F.S w) (box c') :=
    fun _ hx => Continuity.box_mono H.prefix.le_cap (F.labels_mem w hx)
  have hh : EqOn A (B ∘ F.labels w) (F.S w) := fun x hx =>
    (congrArg A (F.X_labels w hx).symm).trans (ha _ (F.labels_mem w hx))
  exact (hc.comp _ hD hm).congr hh (hh h₀)

theorem derivative_pull (ha : ∀ t ∈ box 2, A (F.X w t) = B t)
    (hb : DifferentiableWithinAt ℝ B (box c') z) (hz : z ∈ box 2) (v : Ambient) :
    fderivWithin ℝ A (F.S w) (F.X w z) (R v) = cartesian c' f' dt' B v z := by
  have hd := differentiable_pull H he ha hb hz
  have hc := (H.prefix.graph_smooth.differentiableOn (by simp) _
    (Continuity.box_mono H.prefix.le_cap hz)).hasFDerivWithinAt
  have hX := (R).hasFDerivAt.comp_hasFDerivWithinAt z
    (hc.mono (Continuity.box_mono H.prefix.le_cap))
  have hh : HasFDerivWithinAt (F.X w) ((R).comp (fderivWithin ℝ (Φ f') (box c') z))
      (box 2) z := hX.congr (fun _ hw => position he hw) (position he hz)
  have hd' := hd.hasFDerivWithinAt.comp z hh (fun _ hw => F.mem w hw)
  have hv := (hb.hasFDerivWithinAt.mono (Continuity.box_mono H.prefix.le_cap)).congr
    (fun _ hw => ha _ hw) (ha _ hz)
  have hi := (Continuity.box_unique (by norm_num : (-2:ℝ) < 2) _ hz).eq hd' hv
  have h₁ := DFunLike.congr_fun hi (Continuity.direction f' dt' z v)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,H.prefix.inverse_direction hz] at h₁
  exact h₁

end General

theorem rotate_christ (hz : z ∈ box 2) (v t : Ambient) :
    Chart.christoffel (field g) (F.X w z) (R v) (R t) = R (Continuity.christ g' f' z v t) := by
  rw [position he hz,← Continuity.Rotation.christoffel (F.orthogonal w)
    H.prepared.metric H.prepared.positive,Propagation.christ_eq (LapseBridge.chart H)]

theorem rotate_vector {A : Ambient → Ambient} {B : Label → Ambient}
    (ha : ∀ t ∈ box 2, A (F.X w t) = R (B t))
    (hb : DifferentiableWithinAt ℝ B (box c') z) (hz : z ∈ box 2) (v : Ambient) :
    F.vectorD g w A (F.X w z) (R v) = R (covVector c' g' f' dt' B z v) := by
  have hd := (R).hasFDerivAt.comp_hasFDerivWithinAt z hb.hasFDerivWithinAt
  have hu := Continuity.box_unique H.prefix.cap_pos z (Continuity.box_mono H.prefix.le_cap hz)
  rw [Phase.vectorD,derivative_pull H he (B := R ∘ B) ha hd.differentiableWithinAt hz,
    cartesian,hd.fderivWithin hu,ha _ hz,rotate_christ H he hz,covVector,map_add]
  rfl

theorem rotate_scalar {A : Ambient → ℝ} {B : Label → ℝ}
    (ha : ∀ t ∈ box 2, A (F.X w t) = B t)
    (hb : DifferentiableWithinAt ℝ B (box c') z) (hz : z ∈ box 2) :
    F.gradScalar g w A (F.X w z) = R (scalarGrad c' g' f' dt' B z) := by
  apply (RicciCoordinates.form_invertible (H.prepared.positive _).det_pos.ne').injective
  apply ContinuousLinearMap.ext
  intro V
  obtain ⟨v,rfl⟩ := (Local.iso (F.orthogonal w)).surjective V
  rw [Local.iso_apply,F.scalar_musical H.prepared.positive,derivative_pull H he ha hb hz,
    position he hz,← Local.form_rotate]
  let L : Ambient →L[ℝ] Label :=
    ((dt' z)⁻¹ • innerSL ℝ (Parabolic.Graph.q (slope f' z))).prod Parabolic.Graph.horizontal
  exact (LapseCoefficients.musical (H.measures.definite _) ((fderivWithin ℝ B (box c') z).comp L) _).symm

end Curvature.Initial.LowBounds
