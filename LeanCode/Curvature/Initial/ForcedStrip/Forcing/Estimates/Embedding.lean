import Curvature.Initial.ForcedStrip.Forcing.Estimates.Basic
import Curvature.Initial.ForcedStrip.Forcing.Weak

/-!
# Inclusion into the negative three-halves horizontal norm

In `st:initial-angular:r-forcing`, the first spatial norm uses
surface area and the negative norm uses Cartesian pullback. Apply
(P3)(i) at interior times, where smoothness on the strip supplies
the necessary local extensions. The endpoint slices can be omitted
in the Lebesgue time norm. At order zero use just the contractive
inclusion, for which continuity suffices.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Bulk (pull_measurable)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace MixedEstimate
open LapseMultipliers (scalar scalar_length)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

theorem interior_ae : ∀ᵐ s ∂timeMeasure, s ∈ Ioo (-2:ℝ) 2 := by
  rw [timeMeasure,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem interior_smooth {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2)
    (hu : ContDiffOn ℝ ∞ u (F.inside w)) :
    Leaf.SmoothRow F w s (Leaf.ofReal (Norms.components (scalar ∘ u))) := by
  intro i x hx
  have hi : x ∈ F.inside w := ⟨hx.1,by rwa [hx.2]⟩
  exact ⟨F.inside w,fun y => (u y : ℂ),F.open_inside w,hi,
    Complex.ofRealCLM.contDiff.comp_contDiffOn hu,fun _ _ => rfl⟩

theorem zero_lower (hu : ContinuousOn u (F.S w)) :
    mixedH F w 2 (-3/2) u ≤ mixedH F w 2 0 u := by
  have hm (b : ℝ) : AEMeasurable (fun s => leafH F w s b u) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar hu b).measurable
  rw [mixedH,mixedH,timeLp,timeLp,if_pos (hm _),if_pos (hm _)]
  refine eLpNorm_mono_enorm fun s => ?_
  rw [enorm_eq_self,enorm_eq_self]
  exact Norms.lower_le (by norm_num) _

include H

theorem negative_leaf {s : ℝ} (hs : s ∈ Ioo (-2:ℝ) 2)
    (hu : ContDiffOn ℝ ∞ u (F.inside w)) (hf : leafLp F g w s 1 u < ⊤) :
    leafH F w s (-3/2) u ≤ ENNReal.ofReal CL * leafLp F g w s 1 u := by
  have hz := interior_smooth hs hu
  have he := (H.calculus.leaf.norms.smooth F g w s (Ioo_subset_Icc_self hs) τ.scalar hz).negative_three_halves hz
  have hm : Norms.magnitude g (scalar ∘ u) = fun x => |u x| :=
    funext fun _ => scalar_length _ _
  have ha : leafLp F g w s 1 (fun x => |u x|) = leafLp F g w s 1 u :=
    eLpNorm_norm (F.pullScalar w u s)
  rw [Leaf.hRow_ofReal,scalar_components,Leaf.lpRow_ofReal,hm,ha] at he
  exact he hf

theorem negative_interior (hu : MixedEstimate F g w 1 u A)
    (hs : ContDiffOn ℝ ∞ u (F.inside w)) :
    mixedH F w 2 (-3/2) u ≤ ENNReal.ofReal CL * A := by
  by_cases ht : A = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  have hf := hu.bound.trans_lt (lt_top_iff_ne_top.mpr ht)
  have hm : AEMeasurable (fun s => leafH F w s (-3/2) u) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar hu.continuous _).measurable
  refine (time_ae_le hm hf ?_).trans (mul_le_mul_right hu.bound _)
  filter_upwards [interior_ae,finite_time_ae hf] with s hst hft
  exact negative_leaf H hst hs hft

theorem negative (hu : MixedEstimate F g w 1 u A) (hs : ContDiffOn ℝ ∞ u (F.S w)) :
    mixedH F w 2 (-3/2) u ≤ ENNReal.ofReal CL * A :=
  negative_interior H hu (hs.mono fun _ hx => hx.1)

theorem negative_strip (hsmall : CL*ε ≤ 1/2) (hu : Estimate F g w 2 u A) :
    mixedH F w 2 (-3/2) u ≤ 4 * A :=
  (zero_lower hu.continuous).trans (First.mixed_zero H hsmall hu)

end MixedEstimate
end Curvature.Initial.ForcedStrip.Forcing
