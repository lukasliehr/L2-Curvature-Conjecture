import Curvature.Initial.HeatRecovery.Equation

/-!
# Horizontal entries of the leaf Hessian

For `st:fd067-2:heat-q`, the ambient covariant derivative
of the tangential gradient on the two graph tangent vectors
agrees with the chart Hessian. On the other hand, its two
projected slots recover the ambient representation of the
intrinsic leaf norm, also on the bounding leaves.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
open LapseBridge (ambient tensor levels chart phase X N X_eq mem before geometry smoothData)
open Continuity (a Na bulk leafSup gradLength)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open NormalLapseEstimate (speed_eq R₀)
local notation "aM" => LocalLevels.lapse (ambient H) (phase H)
local notation "p'" => deviation g' f' dt'

def Hessian (g : Field) (f dt : Label → ℝ) (w : Label) :=
  Chart.scalarHessian (γ g f w.1) (fun z => deviation g f dt (w.1,z)) w.2

theorem hessian_axes (hs : s ∈ times b) (y : Plane) (i j : Fin 2) :
    SpatialBounds.Dv c' g' f' dt' (s,y)
      (Parabolic.Graph.X (Graph.slope f' (s,y)) i) (Parabolic.Graph.X (Graph.slope f' (s,y)) j) =
      Hessian g' f' dt' (s,y) (axis i) (axis j) := by
  let R := (chart H).rising
  let D := PrefixLevels.data R (smoothData H)
  let x := point R (before H hs) y
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  let χ := PrefixLevels.leafChart R D.split (before H hs)
  have hc : χ ∈ maximalAtlas P ∞ (PrefixLevels.level (Iio (LapseBridge.c H))
      (LapseBridge.f H) s) := PrefixLevels.leaf_atlas R _ (smoothData H) (before H hs)
  have hx : x ∈ χ.source := point_source R (smoothData H) (before H hs) y
  let L := differential hc hx
  have he (k : Fin 2) :
      D.incl s x (L.symm (axis k)) = Parabolic.Graph.X (Graph.slope f' (s,y)) k := by
    have hh := PrefixLevels.leaf_vectors R (before H hs) D χ hc
      (PrefixLevels.leaf_inverse R _ (before H hs)) x hx k
    rw [show χ x = y from point_coord R (smoothData H) (before H hs) y] at hh
    exact hh.trans (congrArg (fun z => Parabolic.Graph.X z k) (GraphExtension.slope_at hs.1 y))
  have hh := chart_hessian R (smoothData H) (before H hs) D.smooth_lapse y
    (L.symm (axis i)) (L.symm (axis j))
  change Tensor.evaluate Fin.elim0 ![L.symm (axis i),L.symm (axis j)] (D.leafHessian s aM x) =
    Chart.scalarHessian (γ g' (LapseBridge.f H) s) (fun z => aM (X H s z)) y
      (L (L.symm (axis i))) (L (L.symm (axis j))) at hh
  have hb := (D.leaf_hessian_projected s D.smooth_lapse x
    (L.symm (axis i)) (L.symm (axis j))).trans hh
  rw [he,he,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    hessian_value H hs] at hb
  let V := Parabolic.Graph.X (Graph.slope f' (s,y))
  change D.covV (X H s y) (V i) (V j) = _ at hb
  rw [X_eq H hs] at hb
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  exact (LapseRecovery.Model.dv_at (chart H) H.prefix (speed_eq H) hw (V i) (V j)).symm.trans hb

theorem Dv_linear (hw : w ∈ box b) :
    ∃ B : Chart.Form Ambient, ∀ v z : Ambient, SpatialBounds.Dv c' g' f' dt' w v z = B v z := by
  let V := LocalLevels.dP (ambient H) (phase H) aM
  refine ⟨(field g' (Φ f' w)).comp ((levels H).metric.vectorDerivative V (Φ f' w)),?_⟩
  exact fun v z => (LapseRecovery.Model.dv_at (chart H) H.prefix (speed_eq H) hw v z).symm

theorem projected_hessian (hw : w ∈ box b) (v z : Ambient) :
    SpatialBounds.D2a c' g' f' dt' w v z =
      Hessian g' f' dt' w (Continuity.projected g' f' w v) (Continuity.projected g' f' w z) := by
  obtain ⟨s,y⟩ := w
  obtain ⟨B,hB⟩ := Dv_linear H hw
  have he (i j : Fin 2) : B (Parabolic.Graph.X (Graph.slope f' (s,y)) i)
      (Parabolic.Graph.X (Graph.slope f' (s,y)) j) = Hessian g' f' dt' (s,y) (axis i) (axis j) :=
    (hB _ _).symm.trans (hessian_axes H hw.1 y i j)
  rw [SpatialBounds.D2a,hB,← Continuity.expand_projection H.measures.definite v,
    ← Continuity.expand_projection H.measures.definite z]
  conv_rhs =>
    rw [← Sobolev.sum_coord_axis (Continuity.projected g' f' (s,y) v),
      ← Sobolev.sum_coord_axis (Continuity.projected g' f' (s,y) z)]
  simp only [map_sum,map_smul,sum_apply,smul_apply,he]

end Curvature.Initial.HeatRecovery
