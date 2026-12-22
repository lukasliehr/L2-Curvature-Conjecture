import Curvature.Exterior.GraphFields.Control
import Curvature.Exterior.GraphJets
import Curvature.Exterior.Trajectory.Basic

/-!
# Combining the graph estimates

Lemma 70.13 (`st:fd094-1:graph-fields`). A common coefficient
cap through order m+2 controls the metric, the spatial normal,
and all the inputs to the second-form identity. Passing to the
Cartesian norm counts one summand per multi-index.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphFields

open Einstein (X Mat SpatialVector spacePart)
open Interior (Space O)
open Optical.JetProducts (jet nonneg)
open Initial.Annulus (cNorm)
open Initial.Continuity (tensorLength)
open Weighted (JetIndex)

variable {m : ℕ} {τ L P : ℝ} {p : Parameters} {η M H t : ℝ} {f : Fields}
    {j : ℕ} {c : Space} {C : ℕ → ℝ} {d : Comparison p η f j c τ M C}
    {Y : ℝ × Space → Space}

theorem controlled (m : ℕ) (H : ℝ) (hL : 1 ≤ L) (hτ : 0 < τ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      (d : Comparison p η f j c τ M C), Buffered d H Y → t ∈ Icc 0 (width f j) →
      (∀ i ≤ m+2, C i ≤ L) → ∀ z ∈ O (1/4), Control m d Y t z B := by
  obtain ⟨K,hK,hk⟩ := GraphJets.estimate hτ H hL (by omega : 2 ≤ m+2)
  obtain ⟨B,hB,hb⟩ := control m hK hL hτ
  refine ⟨B,hB,?_⟩
  intro p η M t f j c C Y d h ht hc z hz
  exact hb h ht (ball_subset_ball (by norm_num) hz) hc ((hk d h ht hc).2 z hz)

structure Jets (m : ℕ) (d : Comparison p η f j c τ M C)
    (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (P : ℝ) : Prop where
  metric : ∀ z ∈ O (1/4),
    jet m (fun w => d.graphMetric Y t w - 1) z ≤ P * f.enlarged η j
  second : ∀ z ∈ O (1/4), jet m (d.graphSecond Y t) z ≤ P * f.enlarged η j
  spatial : ∀ z ∈ O (1/4),
    jet m (fun w => spacePart (d.graphNormal Y t w)) z ≤ P * f.enlarged η j

theorem Jets.sum (hv : Jets m d Y t P) (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j))
    (hP : 0 ≤ P) (hs : ContDiffOn ℝ ∞ (d.graphSecond Y t) (O (3/8))) :
    cNorm (O (1/4)) m (fun w => d.graphMetric Y t w - 1) +
    cNorm (O (1/4)) m (d.graphSecond Y t) +
    cNorm (O (1/4)) m (fun w => spacePart (d.graphNormal Y t w)) ≤
      ENNReal.ofReal ((3 * Fintype.card (JetIndex m) * P) * f.enlarged η j) := by
  have hi : O (1/4) ⊆ O (3/8) := ball_subset_ball (by norm_num)
  have hg := (GraphJets.induced_smooth h ht).mono hi
  have hn := (d.graphNormal_smooth h.inverse ht).mono hi
  have hc : ContDiffOn ℝ ∞ (fun w => spacePart (d.graphNormal Y t w)) (O (1/4)) :=
    Einstein.CanonicalData.spatialOut.contDiff.comp_contDiffOn hn
  have h₁ := Trajectory.cNorm_of_jet isOpen_ball (hg.sub contDiffOn_const) hv.metric
  have h₂ := Trajectory.cNorm_of_jet isOpen_ball (hs.mono hi) hv.second
  have h₃ := Trajectory.cNorm_of_jet isOpen_ball hc hv.spatial
  have hb := (GraphJets.sizes h).1.trans (GraphJets.sizes h).2.1
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Exterior.GraphFields
