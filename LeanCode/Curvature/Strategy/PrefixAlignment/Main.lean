import Curvature.Strategy.PrefixAlignment.Data

/-!
# Alignment in the retained frame and graph labels

Lemma `st:fd152-4:alignment`. For the constants of the face records and `K_f, C_s, C_A ≥ 1` there is
one threshold such that face records with `η ≤ a`, a planar graph setting at `K_f`, the sharp bounds
at `C_s` and the bounds of `W = d_ωV[v]` and `p = d_ωb[v]` at `C_A` have all the outputs of
`st:a16-alignment:actual` in the graph labels and the original frame.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (Aligned)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Alignment (Background FaceSetting actual_alignment)
open Optical.NormalData (Event Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A}

/-- **Lemma** `st:fd152-4:alignment`. The constants K, C and the threshold a depend only on the
constants and profiles of the face records, on `K_f, C_s, C_A` and on the common choices. The first
part of the conclusion contains the bounds on the translated patches, with inherited labels on all
subintervals and at all single times, and the pointwise isometries. The second part contains
(D1)-(D5) with `1/800` and the alignment with `1/2400` for both phases on all subintervals. The
labels are the graph labels of the record, the settings are the given ones and the frame is the
original frame. -/
theorem prefix_alignment (P : Choices p) (k : RecordConstants) {Kf Cs CA : ℝ} (hf : 1 ≤ Kf)
    (hs : 1 ≤ Cs) (hA : 1 ≤ CA) : ∃ K C a : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 0 < a ∧ a ≤ ((4800*C)^2)⁻¹ ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}
      {I : Inputs P D hs S d z} (F : FaceRecords k I)
      (Q : F.labels.toPrefixLabels.PlanarSettings Kf), z.η ≤ a → SharpBounds Q k.profiles Cs z.η →
      I.TurnBounds F.normal.comparison F.labels.toLabelCharts CA →
      Background.Outputs (B := I.alignmentBackground F.normal.comparison)
        (L := F.labels.toLabelCharts) (fun σ θ c => FaceSetting.ofPlanar (Q σ θ c))
          k.profiles K C z.η ∧
      ∀ σ : Sign, ∀ J ⊆ Icc 0 S, J.OrdConnected →
        ((I.phases.strichartz σ).family (PhasePair.time_slab I.toFramed)).Hypotheses J (1/800) ∧
          Aligned ((I.phases.strichartz σ).family (PhasePair.time_slab I.toFramed)) J (1/2400) := by
  have hK := alignmentCost_bounds (p := p) (k := k)
    (NormalGraph.one_le_prefixConstant k.distortion_nonneg) hf hs hA
  obtain ⟨C,hC,H,-⟩ := actual_alignment k.profiles (alignmentCost p k Kf Cs CA) k.normal
  have hb := zero_lt_one.trans_le k.one_broad
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨alignmentCost p k Kf Cs CA,C,min ((4800*C)^2)⁻¹ k.broad⁻¹,hK.one,hC,
    lt_min (by positivity) (inv_pos.mpr hb),min_le_left _ _,?_⟩
  intro D hs S d z I F Q hz hq ht
  have hr : k.broad * z.η ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) hb.le).trans_eq
      (mul_inv_cancel₀ hb.ne')
  have h := H (F.alignmentData Q hK hr hq ht)
  exact ⟨h.of_enlarge,h.dispersive (hz.trans (min_le_left _ _))⟩

end Curvature.Strategy.Provisional
