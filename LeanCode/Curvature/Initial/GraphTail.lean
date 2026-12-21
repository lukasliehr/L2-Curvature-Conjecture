import Curvature.Initial.GraphTail.Suprema
import Curvature.Initial.GraphMeasures.Volume

/-!
# Norms of continuous lengths on a decaying graph strip

Lemma `st:fd067-1:graph-tail-norms`. The finite powers, essential
suprema and pointwise suprema refer to the same chart. The real
constant `C p` was fixed before choosing any graph or amplitude.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.GraphTail
open Parabolic.Graph (Plane Ambient Field Label Φ)
open Continuity (times box region dV leafSup rho a)

def vol (b : ℝ) (g : Field) (f : Label → ℝ) (p : ℝ≥0∞) (F : Ambient → ℝ) :=
  eLpNorm F p ((dV g).restrict (region b f))

structure Estimate (b : ℝ) (g : Field) (f : Label → ℝ) (F : Ambient → ℝ) (A p : ℝ) : Prop where
  volume_le : vol b g f (ENNReal.ofReal p) F ≤ ENNReal.ofReal (C p * A)
  sup_le : leafSup b g f (ENNReal.ofReal p) (F ∘ Φ f) ≤ ENNReal.ofReal (C p * A)
  continuous : ContinuousOn (trace g f (F ∘ Φ f) p) (times b)
  essential : essSup (trace g f (F ∘ Φ f) p) (volume.restrict (times b)) =
    leafSup b g f (ENNReal.ofReal p) (F ∘ Φ f)
  pointwise : vol b g f ⊤ F = ⨆ x ∈ region b f, ENNReal.ofReal (F x)
  bounded : vol b g f ⊤ F ≤ ENNReal.ofReal A
  lower : ENNReal.ofReal (3/4) * mixed b g f (F ∘ Φ f) p ^ p ≤
    vol b g f (ENNReal.ofReal p) F ^ p
  upper : vol b g f (ENNReal.ofReal p) F ^ p ≤
    ENNReal.ofReal (5/4) * mixed b g f (F ∘ Φ f) p ^ p
  control : ENNReal.ofReal (5/4) * mixed b g f (F ∘ Φ f) p ^ p ≤
    5 * leafSup b g f (ENNReal.ofReal p) (F ∘ Φ f) ^ p

variable {b p A : ℝ} {g : Field} {f dt : Label → ℝ} {F : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt)
    (hc : ContinuousOn F (region b f))

include h hc

theorem transfer (q : ℝ≥0∞) : vol b g f q F = eLpNorm (F ∘ Φ f) q (chart b g f dt) := by
  have he : Measure.map (Φ f) (chart b g f dt) = (dV g).restrict (region b f) := h.volume_map
  have hm : AEMeasurable (Φ f) (chart b g f dt) :=
    h.measurable.mono' (withDensity_absolutelyContinuous _ _)
  rw [vol,← he]
  exact eLpNorm_map_measure (by rw [he]; exact hc.aestronglyMeasurable h.closed_region.measurableSet) hm

theorem volume_sup : vol b g f ⊤ F = ⨆ x ∈ region b f, ‖F x‖ₑ := by
  have hu : ContinuousOn (F ∘ Φ f) (box b) :=
    hc.comp h.smooth_graph.continuousOn (fun _ hw => mem_image_of_mem _ hw)
  have he : eLpNorm (F ∘ Φ f) ⊤ (chart b g f dt) = ⨆ w ∈ box b, ‖F (Φ f w)‖ₑ :=
    chart_sup h.span hu h.rho_continuous (fun w hw => lt_of_lt_of_le (by norm_num)
      (h.rho_bounds w hw).1) h.a_continuous
        (fun w hw => lt_of_lt_of_le (by norm_num) (h.lapse w hw).1)
  rw [transfer h hc,he]
  refine le_antisymm (iSup₂_le fun w hw =>
    le_iSup₂_of_le _ (mem_image_of_mem _ hw) le_rfl) ?_
  refine iSup₂_le fun x hx => ?_
  obtain ⟨w,hw,rfl⟩ := hx
  exact le_iSup₂_of_le w hw le_rfl

theorem estimate (hF : ∀ x ∈ region b f, 0 ≤ F x) (hA : 0 ≤ A)
    (hdec : ∀ w ∈ box b, F (Φ f w) ≤ A * tail w.2)
    (hp : 1 ≤ p) : Estimate b g f F A p := by
  have hd : Decay b (F ∘ Φ f) A := by
    refine ⟨hA,hc.comp h.smooth_graph.continuousOn (fun _ hw => mem_image_of_mem _ hw),?_⟩
    exact fun w hw => (abs_of_nonneg (hF _ (mem_image_of_mem _ hw))).trans_le (hdec w hw)
  have hr (w) (hw : w ∈ box b) := (h.rho_bounds w hw).2
  have hu := hd.trace_continuous h.rho_continuous hr hp
  have hv := hd.compare h.rho_continuous h.a_continuous h.lapse hp
  refine ⟨?_,hd.leaf_sup_bound h.rho_continuous hr hp,hu,time_essSup h.span hu,?_,?_,?_,?_,
    mixed_upper _ _ _ hp h.upper⟩
  · rw [transfer h hc]
    exact hd.volume_bound h.rho_continuous hr h.a_continuous h.lapse hp h.upper
  · rw [volume_sup h hc]
    exact iSup_congr fun x => iSup_congr fun hx => by
      rw [← ofReal_norm,Real.norm_of_nonneg (hF x hx)]
  · rw [volume_sup h hc]
    refine iSup₂_le fun x hx => ?_
    obtain ⟨w,hw,rfl⟩ := hx
    exact (le_iSup₂_of_le w hw le_rfl).trans hd.pointwise
  · rw [transfer h hc]
    exact hv.1
  · rw [transfer h hc]
    exact hv.2

end Curvature.Initial.GraphTail
