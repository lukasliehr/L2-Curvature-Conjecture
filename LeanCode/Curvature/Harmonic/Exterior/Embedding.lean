import Curvature.Harmonic.Exterior.Embedding.Control
import Curvature.Harmonic.Exterior.Embedding.Four
import Curvature.Harmonic.Exterior.Induction.Bounds

/-!
# Lower-order bounds on a smaller exterior

Step 3 of `st:a3-harmonic-order:coordinates`. Apply whole-space H¹
and H² embeddings to each localized derivative. The two extension
costs are uniform in the components and the incoming fields.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart
open Calculus.ProductDerivative (Component Field Word ordered)
open Weighted (exterior vol)

theorem embedding {n : ℕ} {r D : ℝ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hd : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G J : Field), ContDiffOn ℝ ∞ G (exterior r) →
      ContDiffOn ℝ ∞ J (exterior r) → Control G J (n-1) r D → ∀ c : Component, ∀ I : Word,
      (I.length ≤ n-2 → eLpNorm (ordered I (c.value G J)) 6 (vol (exterior (r+1))) ≤
        ENNReal.ofReal C) ∧
      (I.length+3 ≤ n → eLpNorm (ordered I (c.value G J)) ⊤ (vol (exterior (r+1))) ≤
        ENNReal.ofReal C) := by
  let C := 1 + D + (embeddingCost r D 1).toReal + (embeddingCost r D 2).toReal
  have hp := zero_lt_one.trans_le hr
  have h₁ := ENNReal.toReal_nonneg (a := embeddingCost r D 1)
  have h₂ := ENNReal.toReal_nonneg (a := embeddingCost r D 2)
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hc,fun G J hG hJ h c I => ?_⟩
  have hf : ContDiffOn ℝ ∞ (ordered I (c.value G J)) (exterior r) :=
    Induction.factor_smooth hG hJ ⟨c,I⟩
  constructor
  · intro hi
    have hb := h.embedded hp hf (by omega : 1 + I.length ≤ n-1) 6
      (fun _ hm => hm.six_three.1)
    exact hb.trans ((ENNReal.le_ofReal_iff_toReal_le (embeddingCost_finite hp D 1).ne
      (zero_le_one.trans hc)).mpr (by unfold C; linarith))
  · intro hi
    have hb := h.embedded hp hf (by omega : 2 + I.length ≤ n-1) ⊤ (fun _ hm => hm.sup_bound)
    exact hb.trans ((ENNReal.le_ofReal_iff_toReal_le (embeddingCost_finite hp D 2).ne
      (zero_le_one.trans hc)).mpr (by unfold C; linarith))

end Curvature.Harmonic.ExteriorChart
