import Curvature.Initial.StripParabolic.Decay
import Curvature.Initial.GraphExtension

/-!
# Bounded mixed jets from the flat exterior

Use smoothness on the open chart and the rapid approach to a
constant at its planar end. The bounds here need only be finite
for each individual prefix.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open Continuity (rho a)
open MeasurableScale (Data jet)

open GraphExtension.Decay (Fast)
open MeasurableScale (Word)
open Sobolev (directional)

variable {r : ℝ} {f g : Label → ℝ} {U : Set Label} {x : ℝ}

theorem bounded_congr (hf : Bounded r f) (he : EqOn g f (box r)) : Bounded r g := by
  refine ⟨hf.smooth.congr he,fun l => ?_⟩
  obtain ⟨A,hA,h⟩ := hf.bounded l
  exact ⟨A,hA,fun _ hz => by rw [jet_congr he l hz]; exact h _ hz⟩

theorem fast_bounded (hr : -2 < r) (ho : IsOpen U) (hu : box r ⊆ U)
    (hs : ContDiffOn ℝ ∞ f U) (hf : Fast r f x) : Bounded r f := by
  have he (l : Word) : EqOn (jet r f l) (directional (l.map MeasurableScale.direction) f)
      (box r) := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      intro w hw
      have hd := Sobolev.directional_contDiffOn (vs := l.map MeasurableScale.direction) ho
        (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl
          (1+(l.map MeasurableScale.direction).length))) (k := 1) le_rfl
      have hd' := (hd.contDiffAt (ho.mem_nhds (hu hw))).differentiableAt (by norm_num)
      simp only [jet,List.map_cons,directional]
      rw [fderivWithin_congr ih (ih hw),hd'.fderivWithin (Continuity.box_unique hr w hw)]
  have hav (l : List Label) : ∃ c : ℝ, Fast r (directional l f) c := by
    induction l with
    | nil => exact ⟨x,hf⟩
    | cons i l ih => exact ⟨0,ih.choose_spec.deriv i⟩
  refine ⟨hs.mono hu,fun l => ?_⟩
  let L := l.map MeasurableScale.direction
  obtain ⟨c,hc⟩ := hav L
  have h₀ := hc.sub (Fast.const c)
  rw [sub_self] at h₀
  have hcont : ContinuousOn (directional L f) (box r) :=
    ((Sobolev.directional_contDiffOn ho (vs := L) (k := 0)
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (0+L.length))) le_rfl).continuousOn.mono hu)
  obtain ⟨A,hA,ha⟩ := h₀.base.global (hcont.sub continuousOn_const) 0
  refine ⟨A+‖c‖,by positivity,fun w hw => ?_⟩
  have ht := ha w hw
  simp only [Nat.cast_zero,neg_zero,Parabolic.Continuation.Weight.power,Real.rpow_zero,mul_one] at ht
  rw [he l hw]
  exact (norm_le_norm_sub_add _ c).trans (add_le_add ht le_rfl)

end Curvature.Initial.StripParabolic
