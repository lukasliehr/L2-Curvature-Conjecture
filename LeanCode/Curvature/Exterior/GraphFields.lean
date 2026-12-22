import Curvature.Exterior.GraphFields.Centre
import Curvature.Exterior.GraphFields.Combined
import Curvature.Exterior.GraphFields.Second

/-!
# Induced fields and the second form at the centre

Lemma 70.13 (`st:fd094-1:graph-fields`). The order m graph bounds
use the model constants only through m+2. The pointwise conclusion
in the physical chart uses the order-zero choice, separately from
any higher estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphFields

open Einstein (SpatialVector spacePart)
open Interior (Space O)
open Optical.JetProducts (jet nonneg value)
open Initial.Annulus (cNorm)
open Initial.Continuity (tensorLength)
open Weighted (JetIndex)

variable {L τ : ℝ}

theorem jets (m : ℕ) (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      (d : Comparison p η f j c τ M C), Buffered d H Y → t ∈ Icc 0 (width f j) →
      (∀ i ≤ m+2, C i ≤ L) → Jets m d Y t B := by
  obtain ⟨P,hP,hp⟩ := controlled m H hL hτ
  obtain ⟨D,_,hd⟩ := Second.estimate m hP
  refine ⟨max P D,hP.trans (le_max_left _ _),?_⟩
  intro p η M t f j c C Y d h ht hc
  have hh := hp d h ht hc
  have hb := (GraphJets.sizes h).1.trans (GraphJets.sizes h).2.1
  refine ⟨fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · exact (le_add_of_nonneg_left nonneg).trans
      ((hh z hz).fields.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb))
  · have u := hh z hz
    exact (hd h ht (ball_subset_ball (by norm_num) hz) u.state_le u.derivative u.height).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
  · exact (le_add_of_nonneg_right nonneg).trans
      ((hh z hz).fields.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb))

theorem estimate (m : ℕ) (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      (d : Comparison p η f j c τ M C), Buffered d H Y → t ∈ Icc 0 (width f j) →
      (∀ i ≤ m+2, C i ≤ L) →
      (∀ z ∈ O (1/4), Weighted.TensorChange.Comparable (d.graphMetric Y t z) (1/2) 2) ∧
      cNorm (O (1/4)) m (fun w => d.graphMetric Y t w - 1) +
        cNorm (O (1/4)) m (d.graphSecond Y t) +
        cNorm (O (1/4)) m (fun w => spacePart (d.graphNormal Y t w)) ≤
          ENNReal.ofReal (B * f.enlarged η j) := by
  obtain ⟨P,hP,hp⟩ := jets m H hL hτ
  have hc : 0 < Fintype.card (JetIndex m) := Fintype.card_pos_iff.mpr ⟨Weighted.zeroIndex m⟩
  refine ⟨3 * Fintype.card (JetIndex m) * P,by positivity,?_⟩
  intro p η M t f j c C Y d h ht hC
  exact ⟨fun z hz => h.bounds t ht z (ball_subset_ball (by norm_num) hz),
    (hp d h ht hC).sum h ht (zero_le_one.trans hP) (Second.graph_smooth h ht)⟩

theorem physical (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      (d : Comparison p η f j c τ M C), Buffered d H Y → t ∈ Icc 0 f.S →
      (∀ i ≤ 2, C i ≤ L) →
      tensorLength (f.spatial t) (f.k t) c ≤ B * f.enlarged η j / lengthScale (radius j) := by
  obtain ⟨P,hP,hp⟩ := jets 0 H hL hτ
  refine ⟨12 * P,by positivity,?_⟩
  intro p η M t f j c C Y d h ht hC
  have hi := hp d h (centre_time j ht) hC
  rw [mul_assoc]
  exact centre_bound h ht fun z hz => value.trans (hi.second z hz)

end Curvature.Exterior.GraphFields
