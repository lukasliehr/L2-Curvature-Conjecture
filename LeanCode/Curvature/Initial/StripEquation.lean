import Curvature.Initial.LowBounds.Fields
import Curvature.Initial.ForcedStrip.Levels.Joint
import Curvature.Initial.Continuity.GeometricRotation.Slots

/-!
# The scalar geometric equation on the closed strip

For `st:initial-angular:forced-strip:inputs`, take the trace
after rotating the second form, using the positive-root frames
of the two metrics. The open graph equation agrees with the
incoming one through the two caps.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripEquation
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region)
open Local (rotate)
open ForcedStrip (Phase Regular AmbientTensor entries)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Continuity (frame)
open Continuity.GeometricRotation (sum_frame)

section
variable {Q G : Mat 3} (hQ : Qᵀ * Q = 1) (hG : G.PosDef)
local notation "R" => euclideanOperator Q
local notation "X" => (fun i => R (frame (Qᵀ * G * Q) i))
local notation "Y" => frame G

include hQ hG

theorem product (L M : Ambient →L[ℝ] ℝ) :
    (∑ i, L (X i) * M (X i)) = ∑ i, L (Y i) * M (Y i) := by
  have pair (z : Fin 3 → Ambient) :
      ∑ i, (L+M) (z i)^2 = (∑ i, L (z i)^2) + (∑ i, M (z i)^2) +
        2 * ∑ i, L (z i)*M (z i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.add_apply]
    ring
  have hh := sum_frame hQ hG (L+M)
  rw [pair,pair,sum_frame hQ hG L,sum_frame hQ hG M] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel hh)

theorem diagonal (T : Chart.Form Ambient) :
    (∑ i, T (X i) (X i)) = ∑ i, T (Y i) (Y i) := by
  have ht (v : Ambient) : T v v = ∑ j, EuclideanSpace.proj (𝕜 := ℝ) j v * T (axis j) v := by
    have hh := congrArg (fun z => T z v) (Sobolev.sum_coord_axis v).symm
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at hh
    exact hh
  simp_rw [ht]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j =>
    EuclideanSpace.proj (𝕜 := ℝ) j (Y i) * T (axis j) (Y i))]
  exact Finset.sum_congr rfl fun j _ => product hQ hG (EuclideanSpace.proj j) (T (axis j))

end

open LowBounds (theta_eq normal_eq lapse_eq)
open StripParabolic.Transport (position)
variable {C ε d : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {S : WithTop ℝ} {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "f'" => u.solution.f
local notation "g'" => rotate (F.Q w) g
local notation "k'" => rotate (F.Q w) k
include H he

theorem mean {z : Label} (hz : z ∈ box 2) :
    F.H g w (F.X w z) = Parabolic.Graph.mean g' f' z := by
  have heq : g' (Φ f' z) = Qᵀ * g (F.X w z) * Q := by rw [position he hz]; rfl
  rw [Phase.H,← H.prefix.mean_eq (Local.of_radius H.rotated.local_data.toData) hz,
    Continuity.meanExt,heq]
  refine (diagonal (F.orthogonal w) (H.prepared.positive (F.X w z)) (F.thetaForm g w (F.X w z))).symm.trans ?_
  simp only [Phase.thetaForm_apply,theta_eq H he hz]

theorem equation :
    ∀ x ∈ F.S w, F.H g w x - form (k x) (F.N g w x) (F.N g w x) = 1 - F.a g w x := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := LapseBridge.geometry H
  have hh := hu.equation (Φ f' z) ⟨z,hz,rfl⟩
  rw [GraphExtension.Equation,hu.agreement.mean z hz,hu.agreement.normal z hz,
    hu.agreement.lapse z hz] at hh
  rw [mean H he hz,normal_eq H he hz,lapse_eq H he hz,position he hz,← Local.form_rotate]
  exact hh

end Curvature.Initial.StripEquation
