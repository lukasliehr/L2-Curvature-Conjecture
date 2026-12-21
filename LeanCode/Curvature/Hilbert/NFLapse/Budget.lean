import Curvature.Hilbert.NFIntrinsic.Packet

/-!
# L² majorants for sums of continuous nonnegative functions

The estimates use real majorants. In particular no passage to
`toReal` discards a possible infinite intermediate norm.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.ClassicalLapse
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

structure Budget (μ : Measure M) (f : M → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  cont : Continuous f
  bound : eLpNorm f 2 μ ≤ ENNReal.ofReal B

namespace Budget
variable {μ : Measure M} {f g : M → ℝ} {a b : ℝ}

omit [BorelSpace M] in
theorem scale (h : Budget μ f a) {c : ℝ} (hc : 0 ≤ c) :
    Budget μ (fun x => c * f x) (c * a) := by
  refine ⟨mul_nonneg hc h.nonneg,continuous_const.mul h.cont,?_⟩
  change eLpNorm (c • f) 2 μ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right h.bound _

theorem add (h : Budget μ f a) (k : Budget μ g b) :
    Budget μ (fun x => f x + g x) (a + b) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,h.cont.add k.cont,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_add_le h.cont.aestronglyMeasurable k.cont.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add h.bound k.bound)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Budget μ (f i) (A i)) :
    Budget μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) := by
  have ha (i) (hi : i ∈ s) := (h i hi).nonneg
  refine ⟨Finset.sum_nonneg ha,continuous_finsetSum s (fun i hi => (h i hi).cont),?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg ha,show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by
    funext x; rw [Finset.sum_apply]]
  exact (eLpNorm_sum_le (fun i hi => (h i hi).cont.aestronglyMeasurable)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (Finset.sum_le_sum fun i hi => (h i hi).bound)

omit [BorelSpace M] in
theorem dominate (h : Budget μ g b) (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ g x) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal b :=
  (eLpNorm_mono_real (fun x => (Real.norm_of_nonneg (hf x)).trans_le (he x))).trans h.bound

end Budget
end Curvature.ClassicalLapse
