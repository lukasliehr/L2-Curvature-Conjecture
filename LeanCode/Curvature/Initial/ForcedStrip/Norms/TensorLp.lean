import Curvature.Initial.ForcedStrip.Norms.Mixed

/-!
# Comparing area and the component sum in tensor rank

Item (S4) of `st:initial-angular:setting`. The two bounds hold in
the extended nonnegative reals. Their constants depend on the
tensor type and the same slope radius as the scalar comparison.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane slope)
open Continuity (times)
variable {r t : ℕ} {CL ε s : ℝ} {g k : Field} {F : Phase} {w : Sphere}
  {A : Ambient → AmbientTensor r t}
set_option maxHeartbeats 450000

theorem leaf_components_le (h : S1 CL ε g k) (s : ℝ) (A : Ambient → AmbientTensor r t)
    (F : Phase) (w : Sphere) (q : ℝ≥0∞) (i : Slot r t) :
    leafLp F g w s q (components A i) ≤ ENNReal.ofReal (cost r t) *
      leafLp F g w s q (magnitude g A) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
  simp only [Phase.pullScalar,components,magnitude,Real.norm_eq_abs,
    abs_of_nonneg (length_nonneg _ _)]
  exact component_le h _ _ _

theorem leaf_length_le (h : S1 CL ε g k)
    (ha : ∀ i, Continuous (F.pullScalar w (components A i) s)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    leafLp F g w s q (magnitude g A) ≤ ENNReal.ofReal (cost r t) *
      ∑ i, leafLp F g w s q (components A i) := by
  let f := fun i y => ‖F.pullScalar w (components A i) s y‖
  refine le_trans (b := ENNReal.ofReal (cost r t) *
    eLpNorm (∑ i, f i) q (F.chartArea g w s)) ?_ ?_
  · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
    rw [Finset.sum_apply,Real.norm_of_nonneg
      (show 0 ≤ ∑ i, f i y from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    simp only [Phase.pullScalar,magnitude,Real.norm_of_nonneg (length_nonneg _ _)]
    exact length_le h _ _
  · have hh := eLpNorm_sum_le (s := Finset.univ) (μ := F.chartArea g w s) (f := f)
      (fun i _ => (ha i).norm.aestronglyMeasurable) hq
    unfold f at hh
    simp only [eLpNorm_norm] at hh
    exact mul_le_mul_right hh _

def upperCost (r t : ℕ) (CL ε : ℝ) :=
  ENNReal.ofReal (cost r t) * factor CL ε

def lowerCost (r t : ℕ) (CL ε : ℝ) :=
  (Fintype.card (Slot r t) : ℝ≥0∞) * (factor CL ε * ENNReal.ofReal (cost r t))

theorem tensor_comparison (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε)
    (ha : ∀ i, Continuous (F.pullScalar w (components A i) s)) :
    leafLp F g w s 2 (magnitude g A) ≤
        upperCost r t CL ε * componentsH F w s 0 (components A) ∧
    componentsH F w s 0 (components A) ≤
        lowerCost r t CL ε * leafLp F g w s 2 (magnitude g A) := by
  constructor
  · rw [upperCost,mul_assoc,componentsH,Finset.mul_sum]
    exact (leaf_length_le h ha (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (mul_le_mul_right (Finset.sum_le_sum fun i _ => (scalar h hs hb (ha i)).2) _)
  · let D := factor CL ε * (ENNReal.ofReal (cost r t) * leafLp F g w s 2 (magnitude g A))
    refine le_trans (b := ∑ _ : Slot r t, D) (Finset.sum_le_sum fun i _ =>
      (scalar h hs hb (ha i)).1.trans (mul_le_mul_right (leaf_components_le h s A F w 2 i) _)) ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D,lowerCost,mul_assoc]
    exact le_rfl

theorem mixed_tensor (h : S1 CL ε g k)
    (hb : ∀ s ∈ times 2, ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε)
    (ha : ∀ s ∈ times 2, ∀ i, Continuous (F.pullScalar w (components A i) s))
    (hm : AEMeasurable (fun s => componentsH F w s 0 (components A)) timeMeasure)
    (hn : AEMeasurable (fun s => leafLp F g w s 2 (magnitude g A)) timeMeasure) (p : ℝ≥0∞) :
    mixedLp F g w p 2 (magnitude g A) ≤
        upperCost r t CL ε * mixedComponents F w p 0 (components A) ∧
    mixedComponents F w p 0 (components A) ≤
        lowerCost r t CL ε * mixedLp F g w p 2 (magnitude g A) :=
  ⟨time_le p _ hn hm (fun s hs => (tensor_comparison h hs (hb s hs) (ha s hs)).1),
    time_le p _ hm hn (fun s hs => (tensor_comparison h hs (hb s hs) (ha s hs)).2)⟩

end Curvature.Initial.ForcedStrip.Norms
