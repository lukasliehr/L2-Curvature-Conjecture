import Curvature.Initial.Continuity.InitialJet

/-!
# The phase on the closed image

Definition 45.1(A3), `st:initial-cont:setting`. Restricting the
closed-image inverse to the open graph image recovers the open
phase. The differential and the lapse there agree with the continuous
formulas on the closed product.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Prefix
open Parabolic.Graph
open Sobolev (axis)

variable {b : ℝ} {f dt : Label → ℝ} {w : Label} (h : Prefix b f dt)

include h

theorem phase_agrees :
    EqOn (phase 0 (times b) f) (phase 0 (Ioo (-2) b) f) (Parabolic.Graph.image (Ioo (-2) b) f) := by
  rintro _ ⟨z,hz,rfl⟩
  have he : z ∈ box b := ⟨Ioo_subset_Icc_self hz.1,trivial⟩
  rw [h.time.phase_apply h.positive 0 he,h.rising.time.phase_apply h.rising.positive 0 hz]

theorem smooth_phase :
    ContDiffOn ℝ ∞ (phase 0 (times b) f) (Parabolic.Graph.image (Ioo (-2) b) f) :=
  (h.rising.smooth_phase 0).congr h.phase_agrees

theorem phase_value (hw : w ∈ box b) : phase 0 (times b) f (Φ f w) = w.1 := by
  rw [h.time.phase_apply h.positive _ hw,zero_add]

theorem speed_eq (hw : w ∈ strip (Ioo (-2) b)) : speed f w = dt w :=
  ((h.time.derivative w.1 (Ioo_subset_Icc_self hw.1) w.2).hasDerivAt
    (Icc_mem_nhds hw.1.1 hw.1.2)).deriv

theorem derivative_phase (hw : w ∈ strip (Ioo (-2) b)) (v : Ambient) :
    fderiv ℝ (phase 0 (times b) f) (Φ f w) v =
      (dt w)⁻¹ * ⟪q (slope f w),v⟫ := by
  have he := h.phase_agrees.eventuallyEq_of_mem (h.rising.open_image.mem_nhds
    (show Φ f w ∈ Parabolic.Graph.image (Ioo (-2) b) f from ⟨w,hw,rfl⟩))
  rw [he.fderiv_eq,h.rising.derivative_phase _ hw,h.speed_eq hw]

theorem lapse_value (g : Field) (hw : w ∈ box b) :
    lapse g (times b) f dt (Φ f w) = a g f dt w :=
  h.time.lapse_apply h.positive g hw

theorem lapse_inverse {g : Field} (hg : ∀ x, (g x).PosDef) (hw : w ∈ strip (Ioo (-2) b)) :
    lapse g (times b) f dt (Φ f w) = (gradientLength g (phase 0 (times b) f) (Φ f w))⁻¹ := by
  have hh : w ∈ box b := ⟨Ioo_subset_Icc_self hw.1,trivial⟩
  have he := h.phase_agrees.eventuallyEq_of_mem (h.rising.open_image.mem_nhds
    (show Φ f w ∈ Parabolic.Graph.image (Ioo (-2) b) f from ⟨w,hw,rfl⟩))
  have hl : gradientLength g (phase 0 (times b) f) (Φ f w) =
      gradientLength g (phase 0 (Ioo (-2) b) f) (Φ f w) := by
    simp only [gradientLength,metricGradient,Sobolev.classicalGradient,he.fderiv_eq]
  rw [hl,← h.rising.lapse_length _ hg hw,h.rising.lapse_value _ hw,
    h.time.lapse_apply h.positive _ hh,h.speed_eq hw]

theorem lapse_continuous {g : Field} (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    ContinuousOn (lapse g (times b) f dt) (region b f) :=
  (h.smooth_a hg hp).continuousOn.comp h.continuous_inverse fun _ hx =>
    box_mono h.le_cap (labels_mem hx)

end Curvature.Initial.Continuity.Prefix
