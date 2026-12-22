import Curvature.Initial.TrialCurvature.Normal

/-!
# Pointwise curvature control by the height and lower-order terms

Expand each projected slot in the horizontal graph basis. The
coefficients of the expansion are the horizontal components of a
projected unit vector. The resulting trace uses the same ambient
orthonormal frame as the definition of the bootstrap size.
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

local notation "e" => fr h p
local notation "Y" => fun i => ΠM p (e i)
local notation "Dr" => Propagation.derivativeShape c g (plus f) p

include h m

theorem projected_bound (hw : w ∈ box b) (L : Ambient →L[ℝ] ℝ)
    {B : ℝ} (hb : ∀ i, |L (graphVector f w i)| ≤ B) (j : Fin 3) :
    |L (Y j)| ≤ 4 * B := by
  let z := Continuity.projected g f w (e j)
  have he : (Y j : Ambient) = Continuity.projection g f w (e j) :=
    (projection_eq h (h.maps_original hw) _).trans (h.projection_at hw _)
  have hz (i : Fin 2) : |z i| ≤ 2 := by
    change |Parabolic.Graph.horizontal (Continuity.projection g f w (e j)) i| ≤ _
    rw [← he,Parabolic.Graph.horizontal_apply]
    exact (PiLp.norm_apply_le _ _).trans (projected_norm h m hw j)
  rw [he,← Continuity.expand_projection (m.definite) (e j),map_sum]
  refine (ConnectionTrace.sum_bound («A» := 2 * B) fun i => ?_).trans_eq (by push_cast; ring)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul (hz i) (hb i) (abs_nonneg _) (by norm_num)

include P he

theorem projected_three (hw : w ∈ box b) (i j l : Fin 3) :
    |Dr (Y i) (Y j) (Y l)| ≤ 64 * (2 * thirdSize f w + 17000000 * R w) := by
  let B := 2 * thirdSize f w + 17000000 * R w
  have ht (i j : Fin 2) : |Dr (graphVector f w i) (graphVector f w j) (Y l)| ≤ 4 * B := by
    rw [derivative_formula (c := c) (g := g) (f := f) hw]
    apply projected_bound h m hw _ _ l
    intro a
    rw [← derivative_formula (c := c) (g := g) (f := f) hw]
    exact tangent_bound h P he m hw _ _ _
  have hu (i : Fin 2) : |Dr (graphVector f w i) (Y j) (Y l)| ≤ 4 * (4 * B) := by
    rw [derivative_formula (c := c) (g := g) (f := f) hw]
    refine projected_bound h m hw
      ((Incoming.Slots.derivative g χ p (graphVector f w i)).flip (Y l)) ?_ j
    intro a
    rw [ContinuousLinearMap.flip_apply,← derivative_formula (c := c) (g := g) (f := f) hw]
    exact ht _ _
  rw [first_formula (c := c) (g := g) (f := f) hw]
  refine (projected_bound h m hw _ (B := 4 * (4 * B)) ?_ i).trans_eq (by unfold B; ring)
  intro a
  rw [← first_formula (c := c) (g := g) (f := f) hw]
  exact hu _

theorem shape_point (hw : w ∈ box b) :
    thetaLength P.cap g f dt w ≤ 10000000000 * (thirdSize f w + R w) := by
  have hr := forcing_nonneg P.cap g k f dt w
  have ht : 0 ≤ thirdSize f w := Real.sqrt_nonneg _
  let M := 1100000000 * (thirdSize f w + R w)
  have hm (i j l : Fin 3) : |Dr (Continuity.frame (g p) i)
      (Continuity.frame (g p) j) (Continuity.frame (g p) l)| ≤ M := by
    rw [← PrefixTilt.Model.fr_apply h,← PrefixTilt.Model.fr_apply h,← PrefixTilt.Model.fr_apply h]
    exact (normal_remainder h P he m hw _ _ _).trans (by
      unfold M
      linarith only [projected_three h P he m hw i j l,hr,ht])
  rw [Propagation.derivative_length h P (by linarith [h.lower]) le_rfl h.lower hw,
    Propagation.derivativeSize,Continuity.norm₃]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (PrefixTilt.sum3_le (fun i => PrefixTilt.sum3_le (fun j =>
    ConnectionTrace.square_sum (hm i j)))).trans ?_
  push_cast
  unfold M
  linarith only [sq_nonneg (thirdSize f w + R w)]

end Curvature.Initial.TrialCurvature
