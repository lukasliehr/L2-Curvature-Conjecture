import Curvature.Initial.PrefixTilt.Entries
import Curvature.Initial.PrefixTilt.Scalar
import Curvature.Initial.Continuity.Flat.Agreement

/-!
# L² derivative bounds and L⁴ estimates for the entries

For `st:PI-regx:forced-strip:tilt`, apply the same bound on W
to each Cartesian derivative. The incoming trace inequality
and the interior fourth norm are uniform up to the final leaf.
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

def pointK (C : ℝ) := ENNReal.ofReal pointCost * wCost C
def entriesK (C : ℝ) := (Fintype.card Index : ℝ≥0∞) * (scalarCost * pointK C)

theorem pointK_finite (C : ℝ) : pointK C < ⊤ := by
  unfold pointK
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (wCost_finite C)

theorem entriesK_finite (C : ℝ) : entriesK C < ⊤ := by
  unfold entriesK
  have := scalarCost_finite
  have := pointK_finite C
  finiteness

private theorem sum_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℝ) (g : Field) (f : Label → ℝ) (Y : X → Ambient) {B : ℝ≥0∞}
    (hm : ∀ i, AEStronglyMeasurable (row c g f i ∘ Y) μ)
    (hb : ∀ i, eLpNorm (row c g f i ∘ Y) 4 μ ≤ B) :
    eLpNorm (magnitude c g f ∘ Y) 4 μ ≤ (Fintype.card Index : ℝ≥0∞) * B := by
  let G := fun i x => ‖(row c g f i ∘ Y) x‖
  have he : magnitude c g f ∘ Y = ∑ i, G i := by
    funext x
    simp only [Finset.sum_apply,G,Function.comp_apply,Real.norm_eq_abs,magnitude]
  rw [he]
  refine (eLpNorm_sum_le (f := G) (fun i _ => (hm i).norm) (by norm_num)).trans ?_
  refine le_trans (b := ∑ _ : Index, B) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  unfold G
  rw [eLpNorm_norm]
  exact hb i

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "t₀" => H.prefix.cap
local notation "τ" => T b H.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt
include H

theorem bulk_le_W {F : Label → ℝ}
    (hF : ∀ w ∈ box b, ‖F w‖ ≤ pointCost * W t₀ g' f' dt' w) :
    bulk b g' f' 2 F ≤ pointK C * τ := by
  rw [pointK,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (weight_bound H) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  simp only [Function.comp_apply,Real.norm_of_nonneg (W_nonneg ..)]
  exact hF _ (Parabolic.Graph.labels_mem hx)

theorem first_two : bulk b g' f' 2 (firstLength t₀ g' f' dt') ≤ pointK C * τ := by
  obtain ⟨_,_,_,h,he⟩ := extension H
  refine bulk_le_W H fun w hw => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ firstLength t₀ g' f' dt' w from Real.sqrt_nonneg _)]
  exact (points h H.measures H.prefix he hw).1

theorem second_two : bulk b g' f' 2 (secondLength t₀ g' f' dt') ≤ pointK C * τ := by
  obtain ⟨_,_,_,h,he⟩ := extension H
  refine bulk_le_W H fun w hw => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ secondLength t₀ g' f' dt' w from Real.sqrt_nonneg _)]
  exact (points h H.measures H.prefix he hw).2.1

variable (h : GraphExtension.Chart (rotate Q g) (rotate Q k) b c (plus u.solution.f))
    (he : EqOn (speed (plus u.solution.f)) u.solution.dt (box b))
include h he

theorem row_four (i : Index) :
    eLpNorm (row c g' f' i) 4 (stripVolume b g' f') +
      (⨆ s ∈ times b, eLpNorm (fun y => row c g' f' i (Φ f' (s,y))) 4 volume) ≤
      scalarCost * pointK C * τ := by
  have hc := Continuity.Flat.collar u H.rotated.local_data
    ((WithTop.coe_le_coe.mpr H.interval.1).trans_lt H.before)
  refine (scalar H.measures (row_smooth h i) (row_zero h H.prefix hc i)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  let F := fun w => ‖fderiv ℝ (row c g' f' i) (Φ f' w)‖
  have hh : bulk b g' f' 2 F ≤ pointK C * τ := by
    refine bulk_le_W H fun w hw => ?_
    unfold F
    rw [norm_norm]
    exact row_bound h H.measures H.prefix he hw i
  rw [bulk_pull H.prefix (F := F) (V := fun x => ‖fderiv ℝ (row c g' f' i) x‖)
    (fun _ _ => rfl),eLpNorm_norm] at hh
  exact hh

theorem entry_four :
    eLpNorm (magnitude c g' f') 4 (stripVolume b g' f') ≤ entriesK C * τ := by
  rw [entriesK,mul_assoc]
  refine sum_bound c g' f' id ?_ (fun i => le_self_add.trans (row_four H h he i))
  intro i
  have hc : ContinuousOn (row c g' f' i) (region b f') :=
    fun x hx => (row_smooth h i x hx).continuousAt.continuousWithinAt
  exact hc.aestronglyMeasurable H.prefix.closed_region.measurableSet

theorem entry_leaf {s : ℝ} (hs : s ∈ times b) :
    eLpNorm (fun y => magnitude c g' f' (Φ f' (s,y))) 4 volume ≤ entriesK C * τ := by
  rw [entriesK,mul_assoc]
  refine sum_bound c g' f' (fun y => Φ f' (s,y)) ?_ ?_
  · intro i
    have hc : ContinuousOn (row c g' f' i) (region b f') :=
      fun x hx => (row_smooth h i x hx).continuousAt.continuousWithinAt
    exact (Parabolic.Graph.slice_continuous
      (hc.comp H.measures.smooth_graph.continuousOn (FirstOrder.maps b f')) hs).aestronglyMeasurable
  intro i
  exact le_trans (le_iSup₂_of_le s hs le_rfl) (le_add_self.trans (row_four H h he i))

omit h he in
theorem first_four :
    bulk b g' f' 4 (firstLength t₀ g' f' dt') ≤ 36 * entriesK C * τ := by
  obtain ⟨_,_,_,h,he⟩ := extension H
  rw [mul_assoc,show (36:ℝ≥0∞) = ENNReal.ofReal 36 by norm_num]
  refine le_trans ?_ (mul_le_mul_right (entry_four H h he) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 4
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  obtain ⟨w,hw,rfl⟩ := hx
  rw [Function.comp_apply,H.prefix.inverse hw,
    Real.norm_of_nonneg (show 0 ≤ firstLength t₀ g' f' dt' w from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (magnitude_nonneg ..)]
  exact first_magnitude h H.measures H.prefix hw

end Curvature.Initial.PrefixTilt
