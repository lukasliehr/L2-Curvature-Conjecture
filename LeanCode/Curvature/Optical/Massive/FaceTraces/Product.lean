import Curvature.Optical.Massive.FaceTraces.Product.Estimate
import Curvature.Optical.Massive.FaceTraces.Product.Path

/-!
# The integrated order-one product with a smooth covector trace

Lemma `st:fd110-1:face-traces`, second step. Apply the fixed-chart
product rule on almost every slice before applying any constant
endomorphism. The continuous pivot path gives the measurable
order-one representative. The same estimate applies to either
of the smooth covectors in the statement.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {s Z₀ B : ℝ} {z : Time s → Z}
    {z₁ : Time s → Z₁} {u : Time s → V W}

theorem bulk_tensor (hs : s ∈ Ioc 0 1) (hz : Continuous z)
    (hzsm : ∀ t, ∃ f : X → X, ContDiff ℝ ∞ f ∧ ⇑(value (z t)) =ᵐ[volume] f)
    (h₁ : MemLp z₁ 2 (intervalMeasure s))
    (he : ∀ᵐ t ∂intervalMeasure s, Hs.realPhysical zero_le_one (z₁ t) = value (z t))
    (hc : Continuous u) (hZ₀ : 0 ≤ Z₀) (hB : 0 ≤ B) (hZ : ∀ t, ‖z t‖ ≤ Z₀)
    (hu : ∀ t, ∃ g : H (G W), HasWeakGradient ⊤ (Hs.physical zero_le_one (u t)) g ∧
      MemLp g 4 volume ∧ eLpNorm (Hs.physical zero_le_one (u t)) ⊤ volume ≤ ENNReal.ofReal B ∧
      eLpNorm g 4 volume ≤ ENNReal.ofReal B) :
    ∃ w : Time s → V (G W), MemLp w 2 (intervalMeasure s) ∧
      (∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (w t) = tensor (z t) (u t)) ∧
      eLpNorm w 2 (intervalMeasure s) ≤ ENNReal.ofReal bulkTensorCost *
        (eLpNorm z₁ 2 (intervalMeasure s) + ENNReal.ofReal Z₀) * ENNReal.ofReal B := by
  classical
  let Good (t : Time s) (w : V (G W)) := Hs.physical zero_le_one w = tensor (z t) (u t) ∧
    ‖w‖ ≤ bulkTensorCost * (‖z₁ t‖+Z₀) * B
  have hh : ∀ᵐ t ∂intervalMeasure s, ∃ w, Good t w := by
    filter_upwards [he] with t ht
    obtain ⟨f,hf,hz'⟩ := hzsm t
    obtain ⟨g,hg,_,hv,hg'⟩ := hu t
    obtain ⟨w,hw,hn⟩ := Product.single hf hz' ht hB hg hv hg'
    exact ⟨w,hw,hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hZ t)) bulkTensorCost_nonneg) hB)⟩
  let w (t : Time s) := if h : ∃ w, Good t w then h.choose else 0
  have hw : ∀ᵐ t ∂intervalMeasure s, Good t (w t) :=
    hh.mono fun t ht => by rw [show w t = ht.choose from dif_pos ht]; exact ht.choose_spec
  have hm := Product.measurable_lift
    (show Continuous (fun t => tensor (z t) (u t)) from
      (tensor_continuous.comp hz).clm_apply hc) (w := w) (hw.mono fun _ ht => ht.1)
  have hn := Product.integrated hs h₁ bulkTensorCost_nonneg hB hZ₀
    (w := w) (hw.mono fun _ ht => ht.2)
  exact ⟨w,⟨hm,hn.trans_lt (by finiteness)⟩,hw.mono fun _ ht => ht.1,hn⟩

end Curvature.Optical.Massive.FaceTraces
