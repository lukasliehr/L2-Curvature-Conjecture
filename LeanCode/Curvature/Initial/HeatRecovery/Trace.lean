import Curvature.Initial.HeatRecovery.Projection
import Curvature.Initial.HeatRecovery.Hessian
import Curvature.Initial.HeatRecovery.Heat

/-!
# Tangential lapse trace and normal derivative contraction

For `st:fd067-2:heat-q`, sum the two horizontal weak partials
at each level. The normal derivative of the tangential covector
is a contraction of its full derivative against a unit vector.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open StripParabolic (space)
open Continuity (frame length)
open SpatialBounds (NvLength Dv)

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μ" => volume.restrict (box b)


theorem Nv_le (hw : w ∈ box b) :
    NvLength c' g' f' dt' w ≤ DvLength c' g' f' dt' w := by
  let x := Φ f' w
  let e := frame (g' x)
  let n := Parabolic.Graph.normal g' f' w
  obtain ⟨B,hB⟩ := Dv_linear H hw
  have hn : length (g' x) n = 1 := by
    rw [length,show form (g' x) n n = 1 from
      Parabolic.Graph.form_N_self (H.measures.definite x) _,Real.sqrt_one]
  have he (j) : B n (e j) ^ 2 ≤ ∑ i, B (e i) (e j) ^ 2 := by
    have hh := ForcedStrip.VectorTrace.Elliptic.linear_le (H.measures.definite x) (B.flip (e j)) n
    rw [hn,mul_one] at hh
    rw [← sq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mp hh
  unfold NvLength
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [PrefixTilt.Model.parseval (LapseBridge.chart H),Real.sq_sqrt (by positivity)]
  change ∑ j, Dv c' g' f' dt' w n (e j) ^ 2 ≤
    ∑ i, ∑ j, Dv c' g' f' dt' w (e i) (e j)^2
  simp only [hB]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => he j

theorem Nv_bulk :
    bulk b g' f' 2 (NvLength c' g' f' dt') ≤ bulk b g' f' 2 (DvLength c' g' f' dt') := by
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  have hw := Parabolic.Graph.labels_mem hx
  rw [Function.comp_apply,Function.comp_apply,
    Real.norm_of_nonneg (show 0 ≤ NvLength c' g' f' dt' _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ DvLength c' g' f' dt' _ from Real.sqrt_nonneg _)]
  exact Nv_le H hw

theorem v_trace (hs : d^2 * ε ≤ StripParabolic.smallness C) :
    leafSup b g' f' 2 v' ≤ ENNReal.ofReal (96 * heatCost C * L d ε) := by
  let R := ENNReal.ofReal (heatCost C * L d ε)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96),ENNReal.ofReal_ofNat]
  refine iSup₂_le fun t ht => (FirstOrder.leaf_upper H.measures ht (by norm_num) _).trans ?_
  let V (i : Fin 2) := fun y => space i p' (t,y)
  have hv (i) : Continuous (V i) := ((StripParabolic.space_data
    (lapse_data H) i).slice_smooth [] ht).continuous
  have hm (i) : eLpNorm (fun y => |V i y|) 2 volume ≤ R := by
    simpa only [Real.norm_eq_abs] using ((eLpNorm_norm («μ» := volume) (p := 2)
      (V i)).trans_le (first_bound H hs ht i))
  have hd := (eLpNorm_add_le (hv 0).abs.aestronglyMeasurable (hv 1).abs.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (hm 0) (hm 1))
  have hh : ∀ᵐ y ∂volume, ‖v' (t,y)‖ ≤ 6 * ‖|V 0 y| + |V 1 y|‖ := by
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ v' (t,y) from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact v_pointwise H (show (t,y) ∈ box b from ⟨ht,trivial⟩)
  refine (mul_le_mul_right ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2).trans
    (mul_le_mul_right hd _)) _).trans_eq ?_
  rw [ENNReal.ofReal_ofNat]
  change 8 * (6 * (R+R)) = 96 * R
  ring

end Curvature.Initial.HeatRecovery
