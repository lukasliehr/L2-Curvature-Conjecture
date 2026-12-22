import Curvature.Initial.TrialCurvature.Gauss

/-!
# The normal differentiating slot

Use the Ricci version of the level Riccati identity. The other
curvature term is precisely the intrinsic Gaussian curvature of
the same level. Its graph formula is valid through both caps.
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

include h

theorem projected_length (hw : w ∈ box b) (i : Fin 3) :
    √(GM p (Y i) (Y i)) ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  have he : GM p (e i) (e i) = 1 := (ortho h p i i).trans (if_pos rfl)
  rw [LocalLevels.Data.NormalDerivatives.proj_sq D (h.maps_original hw),he]
  exact ⟨zero_le_one,by linarith [sq_nonneg (GM p (NM p) (e i))]⟩

theorem projected_pair (hw : w ∈ box b) (i j : Fin 3) :
    |GM p (Y i) (Y j)| ≤ 1 :=
  ((level h).metric.abs_inner_le p (Y i) (Y j)).trans
    ((mul_le_mul (projected_length h hw i) (projected_length h hw j)
      (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem projected_norm (m : GraphMeasures.Data b g f dt) (hw : w ∈ box b) (i : Fin 3) :
    @norm Ambient _ (Y i) ≤ 2 :=
  (PrefixTilt.norm_le m p _).trans ((mul_le_mul_of_nonneg_left (projected_length h hw i)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _))

theorem riccati (hw : w ∈ box b) (i j : Fin 3) :
    (level h).normalTheta p (Y i) (Y j) +
      (aM p)⁻¹ * (level h).covV p (Y i) (Y j) +
      (level h).mean p * (level h).theta p (Y i) (Y j) -
      Continuity.gauss g f w * GM p (Y i) (Y j) =
      -(level h).metric.ricciValue p (Y i) (Y j) := by
  letI := ((level h).embedded w.1).charted
  let x := leaf h hw
  obtain ⟨v,hv⟩ := ((level h).tangent_iff w.1 x (Y i)).mpr
    ((level h).proj_tangent (h.maps_original hw) _)
  obtain ⟨z,hz⟩ := ((level h).tangent_iff w.1 x (Y j)).mpr
    ((level h).proj_tangent (h.maps_original hw) _)
  have he := (level h).riccati_ricci w.1 x v z
  rw [← (level h).leaf_hessian_projected w.1 (level h).smooth_lapse x v z,
    LocalLevels.Data.gamma,LocalLevels.Data.restrict_apply,hv,hz,gauss_graph h hw] at he
  exact he

include P

theorem projected_theta (hw : w ∈ box b) (i j : Fin 3) :
    |(level h).theta p (Y i) (Y j)| ≤ θ w := by
  have hh := (level h).metric.form_le (level h).theta p (Y i) (Y j)
  rw [tensor_size h P hw] at hh
  have hp : 0 ≤ θ w := Real.sqrt_nonneg _
  refine hh.trans ?_
  have hi := projected_length h hw i
  have hj := projected_length h hw j
  nlinarith only [mul_le_mul_of_nonneg_left hi hp,
    mul_le_mul_of_nonneg_left hj (mul_nonneg hp (Real.sqrt_nonneg (GM p (Y i) (Y i))))]

include he

theorem projected_lapse (hw : w ∈ box b) (i j : Fin 3) :
    |(level h).covV p (Y i) (Y j)| ≤ D2aLength P.cap g f dt w := by
  rw [← LapseRecovery.Model.d2a_eq h P he hw]
  exact LocalLevels.Data.NormalDerivatives.entry
    (fun z : Fin 3 × Fin 3 => (level h).covV p (Y z.1) (Y z.2)) (i,j)

include m

theorem normal_tangent (hw : w ∈ box b) (i j : Fin 3) :
    |(level h).normalTheta p (Y i) (Y j)| ≤ 500 * R w := by
  obtain ⟨hr,_,_,_,hd,hs⟩ := forcing_terms P.cap g k f dt w
  have ht := (lower_terms P.cap g k f dt w).2.1
  have hn := forcing_nonneg P.cap g k f dt w
  have hθ : 0 ≤ θ w := Real.sqrt_nonneg _
  have hb : θ w ^ 2 ≤ R w := (pow_le_pow_left₀ hθ ht 2).trans hs
  have hi : |(aM p)⁻¹| ≤ 2 := by
    have hl : 3/4 ≤ aM p := by
      rw [lapse_eq h (h.maps_original hw),h.lapse_at he hw]
      exact (m.lapse _ hw).1
    rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < aM p))]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 3/4) hl).trans (by norm_num)
  have ha := mul_le_mul hi ((projected_lapse h P he hw i j).trans hd) (abs_nonneg _) (by norm_num)
  have hm := mul_le_mul (mean_le h P hw) (projected_theta h P hw i j) (abs_nonneg _)
    (mul_nonneg (by norm_num) hθ)
  have hk := mul_le_of_le_one_right (abs_nonneg (Continuity.gauss g f w))
    (projected_pair h hw i j)
  have hk' := gauss_le h P m hw
  unfold gaussSource at hk'
  have hc : |(level h).metric.ricciValue p (Y i) (Y j)| ≤ 144 * R w := by
    rw [NormalLapseEstimate.ricci_apply h]
    have hh := bilinear_bound h m p (Chart.ricci (field g) p) (Y i) (Y j)
    change _ ≤ 36 * @norm Ambient _ (Y i) * @norm Ambient _ (Y j) * ricciLength g p at hh
    have hu := projected_norm h m hw i
    have hv := projected_norm h m hw j
    have : 0 ≤ ricciLength g p := Real.sqrt_nonneg _
    refine hh.trans ((show _ ≤ 36 * 2 * 2 * R w by gcongr).trans_eq (by ring))
  rw [← abs_mul] at ha hm hk
  apply abs_le.mpr
  constructor <;> linarith only [riccati h hw i j,hr,hb,hn,hk',(abs_le.mp hk).1,(abs_le.mp hk).2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2]

end Curvature.Initial.TrialCurvature
