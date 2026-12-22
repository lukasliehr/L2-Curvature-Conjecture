import Curvature.Initial.PrefixTilt.Vector

/-!
# Exact agreement of the first derivative lengths

For `st:PI-regx:forced-strip:tilt`, expand a vector output using
Parseval in the ambient metric. The projection in the lapse Hessian
is on its differentiating slot. No lower bound on the lapse is
used for these identities.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PrefixTilt.Model
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame invRoot length)
open SpatialBounds (thetaSize)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))
local notation "N" => LocalLevels.normal (Local.ambient g) (time c (plus f))
local notation "a" => LocalLevels.lapse (Local.ambient g) (time c (plus f))

include h

open LocalLevels.Data.NormalDerivatives (da second hess R2)

theorem map_length (x : Ambient) (V : Ambient → Ambient) :
    LocalLevels.Data.NormalDerivatives.length (fun z : R2 =>
      form (g x) (V (fr h x z.1)) (fr h x z.2)) =
      √(∑ i, length (g x) (V (frame (g x) i))^2) := by
  rw [← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [parseval h,fr_apply]

theorem tangent_at (hx : x ∈ U c (plus f)) (v z : Ambient) :
    (level h).lapseHessian x (LocalLevels.proj (Local.ambient g) (time c (plus f)) x v) z =
      form (g x) (Propagation.tangent c g (plus f) x v) z := by
  rw [LocalLevels.Data.lapseHessian,(level h).hessian_value (level h).smooth_lapse hx,
    projection_eq h hx,gradient_derivative h hx]
  rfl

variable (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
local notation "p" => Φ f w

include he in
theorem da_eq (hw : w ∈ box b) :
    da (Local.ambient g) (time c (plus f)) (Φ f w) = Continuity.gradLength P.cap g f dt w := by
  rw [da,gradient_eq h (h.maps_original hw),
    Propagation.grad_length h P (by linarith [h.lower]) le_rfl he hw]
  rfl

theorem second_eq (hw : w ∈ box b) :
    second (level h) (Φ f w) (fr h (Φ f w)) = thetaSize P.cap g f dt w := by
  have ht (i j : Fin 3) : (level h).theta p (fr h p i) (fr h p j) =
      Continuity.thetaExt P.cap g f dt w (frame (g p) i) (frame (g p) j) := by
    rw [theta_eq h (h.maps_original hw),fr_apply,fr_apply,Propagation.shape_eq h]
    exact h.second_at P hw _ _
  rw [second,← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [ht]
  rfl

include he in
theorem hess_eq (hw : w ∈ box b) :
    hess (level h) (Φ f w) (fr h (Φ f w)) = Continuity.tangentLength P.cap g f dt w := by
  rw [Propagation.tangent_length h P (by linarith [h.lower]) le_rfl he hw]
  unfold hess
  simp only [tangent_at h (h.maps_original hw)]
  exact map_length h p (Propagation.tangent c g (plus f) p)

theorem first_at (hw : w ∈ box b) (v : Ambient) :
    Propagation.normalDerivative c g (plus f) (Φ f w) v =
      SpatialBounds.firstN P.cap g f dt w v := by
  rw [SpatialBounds.firstN,← h.covD_at P hw,h.covariant]
  rfl

theorem first_eq (hw : w ∈ box b) :
    LocalLevels.Data.NormalDerivatives.firstN (level h) (Φ f w) (fr h (Φ f w)) =
      SpatialBounds.firstLength P.cap g f dt w := by
  unfold LocalLevels.Data.NormalDerivatives.firstN
  simp only [normal_derivative h (h.maps_original hw),first_at h P hw]
  exact map_length h p (SpatialBounds.firstN P.cap g f dt w)

include he in
theorem first_le (m : GraphMeasures.Data b g f dt) (hw : w ∈ box b) :
    SpatialBounds.firstLength P.cap g f dt w ≤
      thetaSize P.cap g f dt w + 12 * Continuity.gradLength P.cap g f dt w := by
  have hv : 3/4 ≤ a (Φ f w) := by
    rw [lapse_eq h (h.maps_original hw),h.lapse_at he hw]
    exact (m.lapse _ hw).1
  have hh := LocalLevels.Data.NormalDerivatives.firstN_le (level h) (ortho h (Φ f w))
    (h.maps_original hw) (by norm_num : (0:ℝ) < 3/4) hv
  rw [first_eq h P hw,second_eq h P hw,da_eq h P he hw] at hh
  norm_num at hh
  exact hh

end Curvature.Initial.PrefixTilt.Model
