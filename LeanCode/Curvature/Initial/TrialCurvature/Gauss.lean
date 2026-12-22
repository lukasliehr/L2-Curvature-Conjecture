import Curvature.Initial.TrialCurvature.Tangent
import Curvature.Initial.NormalLapseEstimate.Geometry
import Curvature.Initial.Structure
import Curvature.Calculus.ScalarBound

/-!
# Gauss curvature on the extended leaf

The intrinsic equation is evaluated at the point of the original
chart, using the canonical level containing it. The comparison with
the graph scalar curvature is valid at both ends of the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Module Manifold IsManifold
open scoped Manifold
open PrefixTilt.Model (level fr ortho normal_eq theta_eq projection_eq lapse_eq)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "I" => 𝓘(ℝ,Ambient)
local notation "D" => level h
local notation "GM" => Local.ambient g
local notation "φ" => GraphExtension.time c (plus f)
local notation "NM" => LocalLevels.normal GM φ
local notation "aM" => LocalLevels.lapse GM φ
local notation "ΠM" => LocalLevels.proj GM φ
local notation "χ" => Propagation.shape c g (plus f)
local notation "N" => GraphExtension.normal c g (plus f)

include h

theorem time_eq (hw : w ∈ box b) : φ p = w.1 := by
  obtain ⟨s,y⟩ := w
  rw [← GraphExtension.Phi_at hw.1.1,h.inverse_time (h.subset hw)]

def leaf (hw : w ∈ box b) : LocalLevels.level (U c (plus f)) φ w.1 :=
  ⟨p,h.maps_original hw,time_eq h hw⟩

private theorem same_gauss (hw : w ∈ box b) :
    Continuity.gauss g (plus f) (w.1,w.2) = Continuity.gauss g f w := by
  obtain ⟨s,y⟩ := w
  have he := h.gauss_value (h.subset hw)
  rw [GraphExtension.Phi_at hw.1.1,h.gauss_at hw] at he
  exact he.symm

theorem gauss_graph (hw : w ∈ box b) :
    (level h).gaussCurvature w.1 (leaf h hw) = Continuity.gauss g f w := by
  let d := Local.of_radius h.prepared.toData
  have hs : w.1 ∈ Iio c := hw.1.2.trans_lt h.before
  have he := ((PrefixLevels.leaf_geometry h.rising d hs).2 (leaf h hw)).1
  rw [PrefixLevels.leaf_forward] at he
  have hy : Parabolic.Graph.horizontal (leaf h hw).val = w.2 := Parabolic.Graph.horizontal_Φ _ _
  rw [hy] at he
  exact he.trans (same_gauss h hw)

theorem scalar_le (hw : w ∈ box b) :
    |(level h).metric.scalar p| ≤ 2 * ricciLength g p := by
  have hh := (level h).metric.scalar_sq_le_ricci p
  rw [NormalLapseEstimate.ricci_eq h (h.maps_original hw)] at hh
  have hn : 0 ≤ ricciLength g p := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  linarith only [hh,sq_nonneg (ricciLength g p)]

include P

theorem tensor_size (hw : w ∈ box b) :
    (level h).metric.tensorNorm (Tensor.ofFormField (level h).theta p) = θ w :=
  ((LocalLevels.Data.NormalDerivatives.lengths D (ortho h p) (h.maps_original hw)).1).trans
    (PrefixTilt.Model.second_eq h P hw)

theorem mean_le (hw : w ∈ box b) : |(level h).mean p| ≤ 3 * θ w :=
  ((level h).mean_abs_le p).trans_eq (congrArg (3 * ·) (tensor_size h P hw))

theorem square_eq (hw : w ∈ box b) : (level h).normSq p = θ w ^ 2 := by
  rw [← tensor_size h P hw,(level h).normSq_pair,Bochner.tensorNorm_sq]

include m

theorem gauss_le (hw : w ∈ box b) :
    |Continuity.gauss g f w| ≤ 145 * gaussSource P.cap g f dt w := by
  have hN := PrefixTilt.normal_norm h m hw
  have hr : 0 ≤ ricciLength g p := Real.sqrt_nonneg _
  have hk : |(level h).metric.ricciValue p (NM p) (NM p)| ≤ 144 * ricciLength g p := by
    rw [NormalLapseEstimate.ricci_apply h,normal_eq h (h.maps_original hw)]
    have hh := bilinear_bound h m p (Chart.ricci (field g) p) (N p) (N p)
    change _ ≤ 36 * ‖N p‖ * ‖N p‖ * ricciLength g p at hh
    exact hh.trans ((show _ ≤ 36 * 2 * 2 * ricciLength g p by gcongr).trans_eq (by ring))
  have he := (level h).gauss w.1 (leaf h hw)
  rw [gauss_graph h hw,(level h).determinant] at he
  change Continuity.gauss g f w = (level h).metric.scalar p / 2 -
    (level h).metric.ricciValue p (NM p) (NM p) + ((level h).mean p ^ 2 - (level h).normSq p) / 2 at he
  rw [he,square_eq h P hw,gaussSource,abs_le]
  have hs := abs_le.mp (scalar_le h hw)
  have ht := pow_le_pow_left₀ (abs_nonneg _) (mean_le h P hw) 2
  rw [sq_abs] at ht
  constructor <;> linarith only [hs.1,hs.2,(abs_le.mp hk).1,(abs_le.mp hk).2,
    hr,ht,sq_nonneg ((level h).mean p),sq_nonneg (θ w)]

end Curvature.Initial.TrialCurvature
