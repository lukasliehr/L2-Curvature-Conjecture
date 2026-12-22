import Curvature.Exterior.GraphJets.Source.Pointwise
import Curvature.Exterior.GraphJets.Integrability
import Curvature.Exterior.GraphJets.Bounds

/-!
# Sixth norms of the differentiated graph equations

In `st:fd094-1:graph-jets`, the first differentiated equation
starts from the twelfth norm of the Hessian. Every later one uses
the sixth norm of the highest known derivative. The constants depend
only on the order, the preceding level, the model time and the
coefficient bounds through the next order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space μ J)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {L K τ : ℝ} {q : ℕ}

theorem source_base (hL : 1 ≤ L) (hK : 1 ≤ K) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space} (d : Comparison p η f j c τ M C),
      Buffered d H Y → t ∈ Icc 0 (width f j) → (∀ i ≤ 2, C i ≤ L) →
      Base (u d Y t) (f.enlarged η j) K → ∀ σ : Fin 1 → Fin 3,
      MemLp (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius 1)) ∧
      (eLpNorm (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius 1))).toReal ≤
        D * f.enlarged η j := by
  obtain ⟨B,hB,hfirst⟩ := coefficient_first hL hτ
  refine ⟨firstCost B K,by unfold firstCost; positivity,?_⟩
  intro p η M H t f j c C Y d h ht hc hu σ
  obtain ⟨ha,hab,hb⟩ := sizes h
  refine first_integrability ⟨radius_pos _,radius_le_one _⟩ hB.le (zero_le_one.trans hK)
    ha hab hb (source_continuous h ht σ) hu.mem hu.high ?_
  intro z hz
  obtain ⟨ha',hf⟩ := hfirst h ht (outer_subset _ hz) hc
  exact first_pointwise h ht hz σ ha' hf

theorem source_level (hq : 2 ≤ q) (hL : 1 ≤ L) (hK : 1 ≤ K) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M H t : ℝ} {f : Fields} {j : ℕ}
      {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space} (d : Comparison p η f j c τ M C),
      Buffered d H Y → t ∈ Icc 0 (width f j) → (∀ i ≤ q+1, C i ≤ L) →
      Level q (u d Y t) (f.enlarged η j) K → ∀ σ : Fin q → Fin 3,
      MemLp (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius q)) ∧
      (eLpNorm (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius q))).toReal ≤
        D * f.enlarged η j := by
  obtain ⟨B,hB,hfirst⟩ := coefficient_first hL hτ
  obtain ⟨D,hD,hbound⟩ := coefficient_bounds (show 1 ≤ q by omega)
    (show 1 ≤ K*2 by linarith) hL hτ
  have hc' := sourceCost_pos q hK hB hD
  refine ⟨higherCost (sourceCost q K B D) K,by unfold higherCost; positivity,?_⟩
  intro p η M H t f j c C Y d h ht hc hu σ
  obtain ⟨ha,hab,hb⟩ := sizes h
  refine higher_integrability ⟨radius_pos _,radius_le_one _⟩ hc'.le (zero_le_one.trans hK)
    (ha.trans hab) hb (source_continuous h ht σ) hu.mem hu.high ?_
  intro z hz
  have he := hfirst h ht (outer_subset _ hz) (fun i hi => hc i (by omega))
  have hg := (hu.jet_le z hz).trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hK))
  obtain ⟨hA,hF⟩ := hbound h ht (outer_subset _ hz) hc hg
  exact higher_pointwise h ht hq hB hD hu hz σ he.1 hA hF

end Curvature.Exterior.GraphJets
