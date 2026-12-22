import Curvature.Initial.LapseRecovery.Pointwise

/-!
# Volume and entrywise bounds on the lapse fields

The forward bounds also apply on trial prefixes before the incoming
estimates. Each uses the actual weighted volume and the ordinary
supremum over all closed slices.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

namespace Bulk
open Parabolic.Graph (labels)
open Continuity (dV region)

variable {F G : Label → ℝ} (P : Prefix b f dt)

def lift (b : ℝ) (f F : Label → ℝ) := F ∘ labels (times b) f

include P in
theorem measurable (g : Field) (hF : ContinuousOn F (box b)) :
    AEStronglyMeasurable (lift b f F) ((dV g).restrict (region b f)) :=
  (hF.comp P.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)).aestronglyMeasurable
    P.closed_region.measurableSet

include P in
theorem product (g : Field) (hF : ContinuousOn F (box b)) (hG : ContinuousOn G (box b)) :
    bulk b g f 2 (fun w => F w * G w) ≤ bulk b g f 4 F * bulk b g f 4 G := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have he := eLpNorm_smul_le_mul_eLpNorm (f := lift b f G) (φ := lift b f F) (p := 4) (q := 4) (r := 2)
    (measurable P g hG) (measurable P g hF)
  exact he

include P in
theorem add (g : Field) (hF : ContinuousOn F (box b)) (hG : ContinuousOn G (box b)) :
    bulk b g f 2 (fun w => F w + G w) ≤ bulk b g f 2 F + bulk b g f 2 G :=
  eLpNorm_add_le (measurable P g hF) (measurable P g hG) (by norm_num)

theorem scale (g : Field) (F : Label → ℝ) (n : ℕ) :
    bulk b g f 2 (fun w => (n:ℝ) * F w) = n * bulk b g f 2 F := by
  change eLpNorm ((n:ℝ) • lift b f F) 2 ((dV g).restrict (region b f)) = _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity),ENNReal.ofReal_natCast]
  rfl

include P in
theorem mono (g : Field) (hF : ∀ w ∈ box b, 0 ≤ F w) (h : ∀ w ∈ box b, F w ≤ G w) :
    bulk b g f 2 F ≤ bulk b g f 2 G := by
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem P.closed_region.measurableSet] with x hx
  have hw := Parabolic.Graph.labels_mem hx
  rw [Function.comp_apply,Function.comp_apply,Real.norm_of_nonneg (hF _ hw)]
  exact (h _ hw).trans (le_abs_self _)

end Bulk

variable {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "α" => a g' f' dt'
local notation "δ" => gradLength c' g' f' dt'
local notation "θ" => thetaSize c' g' f' dt'
local notation "T" => tangentLength c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "q" => Na c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂v" => DvLength c' g' f' dt'
local notation "∂²a" => D2aLength c' g' f' dt'

include H

theorem grad_continuous : ContinuousOn δ (box b) := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  exact (PrefixTilt.grad_decay h H.prefix he).choose_spec.cont

theorem tangent_continuous : ContinuousOn T (box b) := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  exact (PrefixTilt.tangent_decay h H.prefix he).choose_spec.cont

theorem theta_continuous : ContinuousOn θ (box b) := by
  obtain ⟨_,_,_,h,_⟩ := PrefixTilt.extension H
  exact (PrefixTilt.theta_decay h H.prefix).choose_spec.cont

theorem bulk_da_sq : bulk b g' f' 2 δ ^ 2 ≤ 5 * leafSup b g' f' 2 δ ^ 2 := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := (PrefixTilt.grad_decay h H.prefix he).choose_spec
  have hm := H.measures
  have hb := (hh.compare hm.rho_continuous hm.a_continuous hm.lapse
    (by norm_num : (1:ℝ) ≤ 2)).2.trans (GraphTail.mixed_upper _ _ _ (by norm_num) hm.upper)
  rw [Propagation.Norms.transfer H.prefix h.prepared hh]
  simpa only [ENNReal.ofReal_ofNat,ENNReal.rpow_ofNat] using hb

theorem bulk_da : bulk b g' f' 2 δ ≤ 3 * leafSup b g' f' 2 δ := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow]
  exact (bulk_da_sq H).trans (mul_le_mul_left (by norm_num) _)

theorem bulk_D2a :
    bulk b g' f' 2 ∂²a ≤ bulk b g' f' 2 T + 9 * bulk b g' f' 4 θ * bulk b g' f' 4 δ := by
  have hm := (theta_continuous H).mul (grad_continuous H)
  have he := Bulk.mono H.prefix g' (F := ∂²a) (G := fun w => T w + 9 * (θ w * δ w))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hw => by rw [← mul_assoc]; exact D2a_le H hw)
  refine he.trans ((Bulk.add H.prefix g' (tangent_continuous H)
    (continuousOn_const.mul hm)).trans (add_le_add le_rfl ?_))
  have hs := Bulk.scale (b := b) (f := f') g' (fun w => θ w * δ w) 9
  norm_num at hs
  erw [hs,mul_assoc]
  exact mul_le_mul_right (Bulk.product H.prefix g' (theta_continuous H) (grad_continuous H)) _

theorem bulk_Dq :
    bulk b g' f' 2 ∂q ≤ 9 * bulk b g' f' 2 T + 9 * bulk b g' f' 4 θ * bulk b g' f' 4 δ := by
  have hm := (theta_continuous H).mul (grad_continuous H)
  have he := Bulk.mono H.prefix g' (F := ∂q) (G := fun w => 9 * T w + 9 * (θ w * δ w))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hw => by rw [← mul_assoc]; exact Dq_le H hw)
  refine he.trans ((Bulk.add H.prefix g' (continuousOn_const.mul (tangent_continuous H))
    (continuousOn_const.mul hm)).trans ?_)
  have hs := Bulk.scale (b := b) (f := f') g' (fun w => θ w * δ w) 9
  have ht := Bulk.scale (b := b) (f := f') g' T 9
  norm_num at hs ht
  erw [hs,ht,mul_assoc (9:ℝ≥0∞) (bulk b g' f' 4 θ)]
  exact add_le_add le_rfl (mul_le_mul_right
    (Bulk.product H.prefix g' (theta_continuous H) (grad_continuous H)) _)

theorem bulk_Dv : bulk b g' f' 2 ∂v ≤ 36 * bulk b g' f' 2 T +
    324 * bulk b g' f' 4 θ * bulk b g' f' 4 δ + 24 * bulk b g' f' 4 δ ^ 2 := by
  have hm := (theta_continuous H).mul (grad_continuous H)
  have hu := (continuousOn_const (c := (36:ℝ))).mul (tangent_continuous H)
  have hv := (continuousOn_const (c := (324:ℝ))).mul hm
  have hz := (continuousOn_const (c := (24:ℝ))).mul ((grad_continuous H).mul (grad_continuous H))
  have he := Bulk.mono H.prefix g' (F := ∂v)
    (G := fun w => 36 * T w + 324 * (θ w * δ w) + 24 * (δ w * δ w))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hw => by
      rw [← mul_assoc (324:ℝ),← sq]; exact Dv_le H hw)
  refine he.trans ((Bulk.add H.prefix g' (hu.add hv) hz).trans ?_)
  have hs := Bulk.scale (b := b) (f := f') g' (fun w => θ w * δ w) 324
  have ht := Bulk.scale (b := b) (f := f') g' T 36
  have hd := Bulk.scale (b := b) (f := f') g' (fun w => δ w * δ w) 24
  norm_num at hs ht hd
  refine add_le_add ((Bulk.add H.prefix g' hu hv).trans ?_) ?_
  · erw [hs,ht,mul_assoc (324:ℝ≥0∞) (bulk b g' f' 4 θ)]
    exact add_le_add le_rfl (mul_le_mul_right
      (Bulk.product H.prefix g' (theta_continuous H) (grad_continuous H)) _)
  · erw [hd,sq]
    exact mul_le_mul_right (Bulk.product H.prefix g' (grad_continuous H) (grad_continuous H)) _

end Curvature.Initial.LapseRecovery
