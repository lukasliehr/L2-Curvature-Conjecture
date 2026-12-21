import Curvature.Harmonic.Exterior.Induction.Basic
import Curvature.Harmonic.Exterior.Embedding.Extension

/-!
# Whole-space bounds from control of the exterior words

There is a coordinate word for each multi-index of a derivative of
the chosen component. Concatenating that word on the left preserves
the order of all previous derivative slots.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart
open Calculus.ProductDerivative (Component Field Word ordered)
open Weighted (MemSobolev unweightedNorm exterior vol euclideanConstant)
open Weighted.ExteriorBound (extend extensionCost extensionCost_finite)

variable {G J : Field} {n s : ℕ} {r D : ℝ} {c : Component} {I : Word}

private theorem length_word (a : Weighted.Index) :
    (Curvature.Mixed.word a).length = Weighted.degree a := by
  simp only [Curvature.Mixed.word,List.length_flatMap,List.length_replicate,
    ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Weighted.degree]

private theorem prefix_word (f : X → ℝ) (I K : Word) :
    ordered K (ordered I f) = ordered (K ++ I) f := by
  induction K with
  | nil => rfl
  | cons a K ih => rw [List.cons_append,Calculus.ProductDerivative.ordered_cons,
      Calculus.ProductDerivative.ordered_cons,ih]

theorem Control.extension (h : Control G J n r D) (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ (ordered I (c.value G J)) (exterior r)) (hs : s + I.length ≤ n) :
    let F := extend r (r+1) (ordered I (c.value G J))
    MemSobolev ⊤ s F ∧ unweightedNorm ⊤ s F ≤
      extensionCost r (r+1) s * ENNReal.ofReal D := by
  have hc := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)
  apply Weighted.ExteriorBound.extension_bound hr (by linarith : r < r+1)
    (Weighted.classical_localSobolev hc) ENNReal.ofReal_lt_top
  intro a
  have ha := Weighted.mem_indices.mp a.property
  have he := Weighted.derivative_classical hc ha
  have hl : (Curvature.Mixed.word a.val ++ I).length ≤ n := by
    rw [List.length_append,length_word]
    exact (Nat.add_le_add_right ha _).trans hs
  rw [eLpNorm_congr_ae he]
  change eLpNorm (ordered (Curvature.Mixed.word a.val) (ordered I (c.value G J))) _ _ ≤ _
  rw [prefix_word]
  exact h c _ hl

def embeddingCost (r D : ℝ) (s : ℕ) :=
  euclideanConstant * (extensionCost r (r+1) s * ENNReal.ofReal D)

theorem embeddingCost_finite (hr : 0 < r) (D : ℝ) (s : ℕ) : embeddingCost r D s < ⊤ :=
  ENNReal.mul_lt_top Weighted.euclideanConstant_finite
    (ENNReal.mul_lt_top (extensionCost_finite hr (by linarith) _) ENNReal.ofReal_lt_top)

theorem Control.embedded (h : Control G J n r D) (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ (ordered I (c.value G J)) (exterior r)) (hs : s + I.length ≤ n)
    (p : ℝ≥0∞) (hp : ∀ F : X → ℝ, MemSobolev ⊤ s F →
      eLpNorm F p volume ≤ euclideanConstant * unweightedNorm ⊤ s F) :
    eLpNorm (ordered I (c.value G J)) p (vol (exterior (r+1))) ≤ embeddingCost r D s := by
  obtain ⟨hm,hb⟩ := h.extension hr hf hs
  have he := Weighted.ExteriorBound.extend_eq hr (by linarith : r < r+1) (ordered I (c.value G J))
  rw [← eLpNorm_congr_ae ((ae_restrict_mem (exterior (r+1)).isOpen.measurableSet).mono
    (fun _ hx => he hx))]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((hp _ hm).trans (mul_le_mul_right hb _))

end Curvature.Harmonic.ExteriorChart
