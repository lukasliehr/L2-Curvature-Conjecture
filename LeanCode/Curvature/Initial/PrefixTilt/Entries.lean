import Curvature.Initial.PrefixTilt.Point
import Curvature.Initial.Continuity.Flat.Fields

/-!
# Components and incoming vanishing

For `st:PI-regx:forced-strip:tilt`, store the three Cartesian
entries of the normal error together with the nine Cartesian
entries of the first covariant derivative. All entries vanish
on the incoming graph and are smooth on an open neighbourhood
of the region.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength)
open SpatialBounds (thetaSize firstLength secondLength normalError partialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Propagation (normalDerivative)
open Continuity (frame)
open Continuity.Flat (Collar)

abbrev Index := Option (Fin 3) × Fin 3

def vector (c : ℝ) (g : Field) (f : Label → ℝ) : Option (Fin 3) → Ambient → Ambient
  | none => fun x => GraphExtension.normal c g (plus f) x - axis 2
  | some i => fun x => normalDerivative c g (plus f) x (axis i)

def row (c : ℝ) (g : Field) (f : Label → ℝ) (i : Index) (x : Ambient) :=
  vector c g f i.1 x i.2

def magnitude (c : ℝ) (g : Field) (f : Label → ℝ) (x : Ambient) :=
  ∑ i, |row c g f i x|

theorem magnitude_nonneg (c : ℝ) (g : Field) (f : Label → ℝ) (x : Ambient) :
    0 ≤ magnitude c g f x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem vector_le (c : ℝ) (g : Field) (f : Label → ℝ) (x : Ambient) (i : Option (Fin 3)) :
    ‖vector c g f i x‖ ≤ magnitude c g f x := by
  refine (column_le _).trans ?_
  rw [magnitude,Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a => ∑ j, |row c g f (a,j) x|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem action_le (c : ℝ) (g : Field) (f : Label → ℝ) (x v : Ambient) :
    ‖normalDerivative c g (plus f) x v‖ ≤ 3 * (‖v‖ * magnitude c g f x) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  rw [map_sum]
  refine (norm_sum_le ..).trans (sum3_le fun i => ?_)
  rw [map_smul,norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le v i) (vector_le c g f x (some i))
    (norm_nonneg _) (norm_nonneg _)

variable (h : GraphExtension.Chart g k b c (plus f))
    (m : GraphMeasures.Data b g f dt) (P : Prefix b f dt)
    (he : EqOn (speed (plus f)) dt (box b))
local notation "L" => Propagation.normalDerivative c g (plus f)
include h

theorem vector_smooth (i : Option (Fin 3)) : ContDiffOn ℝ ∞ (vector c g f i) (U c (plus f)) := by
  cases i with
  | none => exact h.smooth_normal.sub contDiffOn_const
  | some i => exact (Model.first_smooth h).clm_apply (contDiffOn_const (c := axis i))

theorem row_smooth (i : Index) (x : Ambient) (hx : x ∈ region b f) :
    ContDiffAt ℝ ∞ (row c g f i) x := by
  obtain ⟨w,hw,rfl⟩ := hx
  exact (EuclideanSpace.proj (𝕜 := ℝ) i.2).contDiff.contDiffAt.comp _
    ((vector_smooth h i.1).contDiffAt (h.open_U.mem_nhds (h.maps_original hw)))

theorem magnitude_cont : ContinuousOn (magnitude c g f) (region b f) :=
  continuousOn_finsetSum _ fun i _ =>
    (show ContinuousOn (row c g f i) (region b f) from
      fun x hx => (row_smooth h i x hx).continuousAt.continuousWithinAt).abs

include P

theorem row_zero (hc : Collar g k f dt) (i : Index) (y : Plane) :
    row c g f i (Φ f (-2,y)) = 0 := by
  have hw : ((-2:ℝ),y) ∈ box (-1) := ⟨by norm_num [times],trivial⟩
  have hb := Continuity.box_mono h.lower hw
  obtain ⟨_|i,j⟩ := i
  · change (GraphExtension.normal c g (plus f) (Φ f (-2,y)) - axis (2 : Fin 3) : Ambient) j = _
    rw [h.normal_at hb,
      hc.unit_normal hw]
    change (axis (Fin.last 2) - axis (Fin.last 2)) j = _
    rw [sub_self,PiLp.zero_apply]
  change L (Φ f (-2,y)) (axis i) j = _
  rw [Model.first_at h P hb,SpatialBounds.firstN,Continuity.covVector,
    Continuity.Flat.cartesian_const (h.lower.trans P.le_cap) hw
      (fun _ hz => hc.unit_normal hz),hc.connection_zero hw,add_zero,PiLp.zero_apply]

include m

theorem first_magnitude (hw : w ∈ box b) :
    firstLength P.cap g f dt w ≤ 36 * magnitude c g f (Φ f w) := by
  let r := magnitude c g f (Φ f w)
  have hr : 0 ≤ r := magnitude_nonneg ..
  have hi (i : Fin 3) : Continuity.length (g (Φ f w))
      (SpatialBounds.firstN P.cap g f dt w (frame (g (Φ f w)) i)) ≤ 12*r := by
    rw [← Model.first_at h P hw]
    refine (length_le m _ _).trans ?_
    have he := (action_le c g f (Φ f w) (frame (g (Φ f w)) i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (frame_le m _ _) hr)
        (by norm_num))
    change _ ≤ 3 * (2*r) at he
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by change 0 ≤ 36*r; positivity,?_⟩
  refine (sum3_le fun i => pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi i) 2).trans ?_
  change 3 * (12*r)^2 ≤ (36*r)^2
  nlinarith [sq_nonneg r]

include he in
theorem row_bound (hw : w ∈ box b) (i : Index) :
    ‖fderiv ℝ (row c g f i) (Φ f w)‖ ≤ pointCost * W P.cap g f dt w := by
  have hb := points h m P he hw
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (zero_le_one.trans pointCost_one) (W_nonneg ..)) fun v => ?_
  have hd := ((vector_smooth h i.1).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have hv : fderiv ℝ (row c g f i) (Φ f w) v =
      (fderiv ℝ (vector c g f i.1) (Φ f w) v) i.2 :=
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i.2).hasFDerivAt.comp _
      hd.hasFDerivAt).fderiv v
  rw [hv]
  refine (PiLp.norm_apply_le _ _).trans ?_
  cases i.1 with
  | none =>
    rw [vector,fderiv_sub_const]
    exact (ordinary_normal h m P hw v).trans (mul_le_mul_of_nonneg_right hb.2.2.1 (norm_nonneg _))
  | some j =>
    have hl := ((Model.first_smooth h).contDiffAt
      (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
    rw [vector,(Chart.hasFDerivAt_eval hl.hasFDerivAt (axis j)).fderiv]
    exact (ordinary_first h m P hw v j).trans (mul_le_mul_of_nonneg_right hb.2.2.2 (norm_nonneg _))

end Curvature.Initial.PrefixTilt
