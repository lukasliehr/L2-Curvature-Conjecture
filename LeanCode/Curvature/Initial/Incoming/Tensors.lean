import Curvature.Initial.Incoming.Vector

/-!
# Incoming estimates for k and the second fundamental form

Apply the same tensor estimate first to the rotated Cartesian
field and then to the ambient extension of the shape tensor.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (plus)
open Slots (twoField)
open FirstOrder (tensorCost)
open FirstOrder.Tensor (Slot)
open Continuity (thetaExt)

def tensorEntries (F : Label → Ambient → Ambient → ℝ)
    (i : FirstOrder.Tensor.Slot 1 0 2) (w : Label) :=
  F w (axis (i.2.2 0)) (axis (i.2.2 1))

theorem derivative_size {c : ℝ} {g : Field} {f : Label → ℝ} {x : Ambient}
    (ht : DifferentiableAt ℝ (Propagation.shape c g f) x) :
    Continuity.norm₃ (g x) (Chart.formD (field g) (Propagation.shape c g f) x) =
      Propagation.derivativeSize c g f x := by
  have he : Chart.formD (field g) (Propagation.shape c g f) x = Propagation.derivativeShape c g f x := by
    funext Y Z W
    rw [Chart.formD_apply ht,Propagation.derivativeShape]
  rw [he]
  rfl

variable {C ε b : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)
local notation "g" => (rotate Q g₀)
local notation "k" => (rotate Q k₀)
local notation "f" => u.solution.f
local notation "dt" => u.solution.dt
local notation "a" => H.prefix.cap
include H

theorem k_derivative :
    bulk b g f 2 (derivativeLength g k ∘ Φ f) ≤ ENNReal.ofReal (C * ε) := by
  rw [bulk_eq H.measures (F := derivativeLength g k ∘ Φ f) (G := derivativeLength g k) (fun _ _ => rfl)]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (split H.rotated.geometric).2

theorem k_estimate : Control b g f (tensorLength g k ∘ Φ f)
    (tensorEntries (fun w u v => field k (Φ f w) u v))
    (ENNReal.ofReal (tensorCost 1 0 2 C * C * ε)) := by
  have hh : ContDiff ℝ (∞:ℕ∞ω) (field k) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular H.rotated.local_data.tensor.contDiffOn)
  have he := (k_derivative H).trans_lt ENNReal.ofReal_lt_top
  rw [mul_assoc,ENNReal.ofReal_mul (zero_le_one.trans (FirstOrder.tensorCost_one 1 0 2 C))]
  refine Control.mono (transfer H (F := tensorLength g k ∘ Φ f) (U := tensorEntries (fun w u v => field k (Φ f w) u v)) (twoField (field k)) (Slots.smooth_two fun _ _ => hh.contDiffAt)
    ?_ ?_ (fun _ _ _ => rfl) ?_ he) (mul_le_mul_right (k_derivative H) _)
  · intro w _
    exact Slots.length_two _ _
  · intro w hw
    exact Slots.deriv_two H.measures (mem_image_of_mem _ hw) (hh.differentiable (by simp) _)
  intro i y
  have ho : k (Φ f (-2,y)) = 0 := by
    rw [Continuity.Flat.position ((collar H).height (-2) (left_mem_Icc.mpr (by norm_num))) y]
    exact (H.rotated.local_data.exterior_closed _ (Continuity.Flat.lower (by norm_num) _)).2
  change field k (Φ f (-2,y)) (axis (i.2.2 0)) (axis (i.2.2 1)) = _
  rw [field,ho]
  simp [RicciCoordinates.form_apply]

theorem theta_estimate {J : ℝ} (hd : bulk b g f 2 (thetaLength a g f dt) ≤ ENNReal.ofReal J) :
    Control b g f (thetaSize a g f dt) (tensorEntries (thetaExt a g f dt))
      (ENNReal.ofReal (tensorCost 1 0 2 C * J)) := by
  obtain ⟨c,_,_,h,_⟩ := PrefixTilt.extension H
  let T := Propagation.shape c g (plus f)
  have hT (x) (hx : x ∈ region b f) : ContDiffAt ℝ (∞:ℕ∞ω) T x := by
    obtain ⟨w,hw,rfl⟩ := hx
    exact (Propagation.shape_smooth h).contDiffAt (h.open_U.mem_nhds (h.maps_original hw))
  have hs (w) (hw : w ∈ box b) (Y Z : Ambient) :
      T (Φ f w) Y Z = thetaExt a g f dt w Y Z :=
    (Propagation.shape_eq h _ Y Z).trans (h.second_at H.prefix hw Y Z)
  rw [ENNReal.ofReal_mul (zero_le_one.trans (FirstOrder.tensorCost_one 1 0 2 C))]
  refine Control.mono (transfer H (F := thetaSize a g f dt) (U := tensorEntries (thetaExt a g f dt)) (twoField T) (Slots.smooth_two hT)
    ?_ ?_ (fun i w hw => hs w hw (axis (i.2.2 0)) (axis (i.2.2 1))) ?_ (hd.trans_lt ENNReal.ofReal_lt_top))
    (mul_le_mul_right hd _)
  · intro w hw
    refine (Slots.length_two (g (Φ f w)) (T (Φ f w))).trans ?_
    exact congrArg (Continuity.norm₂ (g (Φ f w))) (funext fun Y => funext (hs w hw Y))
  · intro w hw
    have hx : Φ f w ∈ region b f := mem_image_of_mem _ hw
    have hh := (hT _ hx).differentiableAt (by simp)
    rw [Slots.deriv_two H.measures hx hh,Propagation.derivative_length h H.prefix
      H.measures.span le_rfl H.interval.1 hw]
    exact @derivative_size c g (plus f) (Φ f w) hh
  intro i y
  exact (hs _ (initial H y) (axis (i.2.2 0)) (axis (i.2.2 1))).trans ((collar H).theta_zero
    (H.interval.1.trans H.prefix.le_cap) (show ((-2:ℝ),y) ∈ box (-1) from
      ⟨left_mem_Icc.mpr (by norm_num),trivial⟩) _ _)

end Curvature.Initial.Incoming
