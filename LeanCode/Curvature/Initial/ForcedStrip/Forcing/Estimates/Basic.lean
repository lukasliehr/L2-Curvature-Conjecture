import Curvature.Initial.ForcedStrip.Forcing.First.Strong
import Curvature.Initial.ForcedStrip.VectorTrace.Time

/-!
# Mixed estimates of scalar factors on the closed strip

For `st:initial-angular:r-forcing`, record a bound for the actual
mixed size, with continuity of the scalar function that realizes
it. This applies to lengths, including at zeros, as well as signed
entries. The spatial and time measures are kept separate.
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

structure MixedEstimate (F : Phase) (g : Field) (w : Sphere) (p : ℝ≥0∞)
    (u : Ambient → ℝ) (A : ℝ≥0∞) : Prop where
  continuous : ContinuousOn u (F.S w)
  bound : mixedLp F g w 2 p u ≤ A

namespace MixedEstimate

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

theorem enlarge (hu : MixedEstimate F g w p u A) (h : A ≤ B) :
    MixedEstimate F g w p u B := ⟨hu.continuous,hu.bound.trans h⟩

include H

theorem measurable (hu : ContinuousOn u (F.S w)) (p : ℝ≥0∞) :
    AEMeasurable (fun s => leafLp F g w s p u) timeMeasure := by
  by_cases hp : p = 0
  · simp [leafLp,hp,aemeasurable_const]
  by_cases ht : p = ⊤
  · subst p
    have hc (y : Plane) : Continuous (fun t : times 2 => u (F.X w (t,y))) :=
      (Measurable.continuous_pull hu).comp_continuous
        (continuous_subtype_val.prodMk continuous_const) (fun t => ⟨t.property,trivial⟩)
    have he (s : times 2) : leafLp F g w s ⊤ u = ⨆ y : Plane, ‖u (F.X w (s,y))‖ₑ := by
      have hh : Continuous (F.pullScalar w u s) :=
        hu.comp_continuous (F.chart w s.property).1.continuous (fun _ => F.mem w ⟨s.property,trivial⟩)
      rw [Norms.leaf_sup H.ambient s.property hh,F.level w s.property,EntireGraph.P,iSup_range]
      rfl
    refine aemeasurable_restrict_of_measurable_subtype measurableSet_Icc ?_
    change _root_.Measurable (fun t : times 2 => leafLp F g w t ⊤ u)
    simp_rw [he]
    exact (lowerSemicontinuous_iSup (fun y => (hc y).enorm.lowerSemicontinuous)).measurable
  exact VectorTrace.Mixed.leaf_measurable H hu hp ht

theorem of_strip (hsmall : CL*ε ≤ 1/2) (hu : Estimate F g w 2 u A) :
    MixedEstimate F g w 2 u (2*A) :=
  ⟨hu.continuous,First.mixed_two H hsmall hu⟩

theorem of_leaf (hu : ContinuousOn u (F.S w))
    (hs : timeSup (fun s => leafLp F g w s p u) ≤ A) :
    MixedEstimate F g w p u (A * 2) := by
  refine ⟨hu,?_⟩
  rw [mixedLp,timeLp,if_pos (measurable H hu p)]
  refine le_trans (eLpNorm_mono_enorm_ae ?_) (VectorTrace.Time.time_const A).le
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s ht
  rw [enorm_eq_self,enorm_eq_self]
  exact (le_iSup₂_of_le s ht le_rfl).trans hs

theorem mono_norm (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w))
    (he : ∀ x ∈ F.S w, ‖v x‖ ≤ ‖u x‖) : MixedEstimate F g w p v A := by
  refine ⟨hv,le_trans ?_ hu.bound⟩
  rw [mixedLp,mixedLp,timeLp,timeLp,if_pos (measurable H hv p),if_pos (measurable H hu.continuous p)]
  refine eLpNorm_mono_enorm_ae ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  rw [enorm_eq_self,enorm_eq_self]
  exact eLpNorm_mono fun y => he _ (F.mem w (z := (s,y)) ⟨hs,trivial⟩)

theorem mono (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w))
    (he : ∀ x ∈ F.S w, |v x| ≤ u x) : MixedEstimate F g w p v A :=
  mono_norm H hu hv fun x hx => (he x hx).trans (le_abs_self _)

theorem abs (hu : MixedEstimate F g w p u A) :
    MixedEstimate F g w p (fun x => |u x|) A :=
  mono_norm H hu hu.continuous.abs (fun _ _ => by simp)

theorem add (hu : MixedEstimate F g w p u A) (hv : MixedEstimate F g w p v B)
    (hp : 1 ≤ p) : MixedEstimate F g w p (fun x => u x + v x) (A+B) := by
  have hc : ContinuousOn (fun x => u x + v x) (F.S w) := hu.continuous.add hv.continuous
  refine ⟨hc,le_trans ?_ (add_le_add hu.bound hv.bound)⟩
  have hm := measurable H hu.continuous p
  have hn := measurable H hv.continuous p
  simp only [mixedLp,timeLp,if_pos hm,if_pos hn,if_pos (measurable H hc p)]
  refine le_trans (eLpNorm_mono_enorm_ae ?_)
    (eLpNorm_add_le hm.aestronglyMeasurable hn.aestronglyMeasurable (by norm_num))
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  simp only [enorm_eq_self,Pi.add_apply]
  exact eLpNorm_add_le (pull_measurable hu.continuous hs) (pull_measurable hv.continuous hs) hp

end MixedEstimate
end Curvature.Initial.ForcedStrip.Forcing
