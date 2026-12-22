import Curvature.Initial.PrefixTilt.Connection

/-!
# A common spatial majorant

For `st:PI-regx:forced-strip:tilt`, collect the six terms of
the prefix norm and the metric derivative and its square. The
square costs at most a constant times ε since ε ≤ 1.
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

def W (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  thetaSize c g f dt w + gradLength c g f dt w +
  thetaLength c g f dt w + tangentLength c g f dt w +
  thetaSize c g f dt w ^ 2 + gradLength c g f dt w ^ 2 +
  partialLength g (Φ f w) + partialLength g (Φ f w) ^ 2

def wCost (C : ℝ) : ℝ≥0∞ :=
  1 + 8 * ENNReal.ofReal (√2 * C) + (8 * ENNReal.ofReal (metricCost C))^2

theorem wCost_finite (C : ℝ) : wCost C < ⊤ := by unfold wCost; finiteness

theorem W_nonneg (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) : 0 ≤ W c g f dt w := by
  unfold W thetaSize Continuity.norm₂ gradLength Continuity.length
    thetaLength Continuity.norm₃ tangentLength partialLength
  positivity

theorem eps_le (b c ε : ℝ) (g : Field) (f dt : Label → ℝ) :
    ENNReal.ofReal ε ≤ T b c ε g f dt := by
  unfold T
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans le_self_add))))

theorem bulk_pull (P : Prefix b f dt) {F : Label → ℝ} {V : Ambient → ℝ}
    (he : ∀ w ∈ box b, F w = V (Φ f w)) (p : ℝ≥0∞) :
    bulk b g f p F = eLpNorm V p (stripVolume b g f) := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem P.closed_region.measurableSet] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [Function.comp_apply,P.inverse hz,he _ hz]

private theorem bulk_add (P : Prefix b f dt) {F G : Label → ℝ} (hf : ContinuousOn F (box b))
    (hg : ContinuousOn G (box b)) :
    bulk b g f 2 (fun z => F z + G z) ≤ bulk b g f 2 F + bulk b g f 2 G := by
  have hm {V : Label → ℝ} (hv : ContinuousOn V (box b)) :
      AEStronglyMeasurable (V ∘ labels (times b) f) (stripVolume b g f) :=
    (hv.comp P.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)).aestronglyMeasurable
      P.closed_region.measurableSet
  exact eLpNorm_add_le (hm hf) (hm hg) (by norm_num)

private theorem bulk_square (b : ℝ) (g : Field) (f F : Label → ℝ) :
    bulk b g f 2 (fun z => F z ^ 2) = bulk b g f 4 F ^ 2 := by
  have he (v : Ambient → ℝ) (μ : Measure Ambient) :
      eLpNorm (fun x => v x ^ 2) 2 μ = eLpNorm v 4 μ ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := μ) (p := 2) v (by norm_num : (0:ℝ) < 2)
  exact he _ _

private theorem combine (P : Prefix b f dt)
    {A B D E G : Label → ℝ}
    (ha : ContinuousOn A (box b)) (hb : ContinuousOn B (box b))
    (hd : ContinuousOn D (box b)) (he : ContinuousOn E (box b))
    (hg : ContinuousOn G (box b)) :
    bulk b g f 2 (fun z => A z + B z + D z + E z + A z ^ 2 + B z ^ 2 + G z + G z ^ 2) ≤
      bulk b g f 2 A + bulk b g f 2 B + bulk b g f 2 D + bulk b g f 2 E +
        bulk b g f 4 A ^ 2 + bulk b g f 4 B ^ 2 + bulk b g f 2 G + bulk b g f 4 G ^ 2 := by
  rw [← bulk_square,← bulk_square,← bulk_square]
  have add {V W : Label → ℝ} {x y : ℝ≥0∞} (hv : ContinuousOn V (box b))
      (hw : ContinuousOn W (box b)) (hx : bulk b g f 2 V ≤ x) (hy : bulk b g f 2 W ≤ y) :
      bulk b g f 2 (V + W) ≤ x + y := (bulk_add P hv hw).trans (add_le_add hx hy)
  have h₁ := add ha hb (x := bulk b g f 2 A) (y := bulk b g f 2 B) le_rfl le_rfl
  have h₂ := add (ha.add hb) hd h₁ le_rfl
  have h₃ := add ((ha.add hb).add hd) he h₂ le_rfl
  have hu := ((ha.add hb).add hd).add he
  have h₄ := add hu (ha.pow 2) h₃ le_rfl
  have h₅ := add (hu.add (ha.pow 2)) (hb.pow 2) h₄ le_rfl
  have hv := (hu.add (ha.pow 2)).add (hb.pow 2)
  exact add (hv.add hg) (hg.pow 2) (add hv hg h₅ le_rfl) le_rfl

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "t₀" => H.prefix.cap
local notation "τ" => T b H.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt
include H

theorem weight_bound : bulk b g' f' 2 (W t₀ g' f' dt') ≤ wCost C * τ := by
  obtain ⟨c,_,_,h,he⟩ := extension H
  have hm := H.measures
  have ha := (theta_decay h H.prefix).choose_spec.cont
  have hb := (grad_decay h H.prefix he).choose_spec.cont
  have hd := (derivative_decay h H.prefix).choose_spec.cont
  have hv := (tangent_decay h H.prefix he).choose_spec.cont
  have hg := (partial_continuous hm.metric).comp_continuousOn hm.smooth_graph.continuousOn
  have hh := combine (g := g') H.prefix ha hb hd hv hg
  let G := partialLength g' ∘ Φ f'
  have he' (p : ℝ≥0∞) : 1 ≤ p → bulk b g' f' p G ≤ 8 * eLpNorm (partialLength g') p volume := by
    intro hp
    rw [bulk_pull H.prefix (F := G) (V := partialLength g') (fun _ _ => rfl)]
    exact FirstOrder.ambient_upper hm hp _
  obtain ⟨_,_,ht⟩ := metric_data H
  have h₂ := (he' 2 (by norm_num)).trans (mul_le_mul_right (le_self_add.trans H.derivative_bound) _)
  have h₄ := (he' 4 (by norm_num)).trans
    (mul_le_mul_right (le_self_add.trans (le_self_add.trans ht)) _)
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (zero_le_one.trans H.prepared.constant)),
    ← mul_assoc] at h₂
  rw [← mul_assoc] at h₄
  have hε := eps_le b t₀ ε g' f' dt'
  have hε' : ENNReal.ofReal ε ^ 2 ≤ τ :=
    (show ENNReal.ofReal ε ^ 2 ≤ ENNReal.ofReal ε by
      rw [sq]; exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.prepared.unit_size)).trans hε
  refine hh.trans ?_
  rw [wCost,add_mul,add_mul,one_mul]
  refine add_le_add (add_le_add ?_ (h₂.trans (mul_le_mul_right hε _)))
    ((pow_le_pow_left₀ zero_le h₄ 2).trans ?_)
  · unfold T
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_add_self le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl
  rw [mul_pow]
  exact mul_le_mul_right hε' _

end Curvature.Initial.PrefixTilt
