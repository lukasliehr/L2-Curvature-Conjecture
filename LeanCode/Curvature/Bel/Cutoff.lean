import Curvature.Bel.Background
import Curvature.Bel.Cutoff.Measure
import Curvature.Bel.Cutoff.Charts
import Curvature.Measure.Holder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Background results for slab cutoffs

Remark 19.18 (`st:bel:cutoff-background`). The files on product
measures and charts cover items (4), (7), (11) and (12). The
compactness, square-sum and time calculus statements here cover
(1), (9) and (10), including empty index types and equal endpoints.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cutoff

section Compactness

variable {X : Type*} [MetricSpace X] {K : Set X}

theorem compact_iff : IsCompact K ↔ TotallyBounded K ∧ IsComplete K :=
  isCompact_iff_totallyBounded_isComplete

theorem closed_complete [CompleteSpace X] (h : IsClosed K) : IsComplete K :=
  h.isComplete

theorem compact_subsequence (h : IsCompact K) {x : ℕ → X} (hx : ∀ n, x n ∈ K) :
    ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p) :=
  h.tendsto_subseq hx

theorem proper_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ProperSpace E ∧ ∀ s : Set E, IsClosed s → Bornology.IsBounded s → IsCompact s := by
  letI := FiniteDimensional.proper ℝ E
  exact ⟨inferInstance,fun _ => Metric.isCompact_of_isClosed_isBounded⟩

end Compactness

section Schwarz

/-- The same real estimate works for real or complex functions. -/
theorem integral_schwarz {X 𝕜 : Type*} [MeasurableSpace X] [NormedField 𝕜]
    {μ : Measure X} {f g : X → 𝕜} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖f x * g x‖) μ ∧
    (∫ x, ‖f x * g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  obtain ⟨hm,_,hb⟩ := holder_norm_mul_norm
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) hf hg
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hm.1] at hb
  simp only [norm_mul,norm_norm] at hb ⊢
  exact ⟨memLp_one_iff_integrable.mp hm,hb⟩

theorem array_schwarz {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    |∑ i ∈ s, x i * y i| ≤ Real.sqrt (∑ i ∈ s, x i^2) * Real.sqrt (∑ i ∈ s, y i^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact Background.schwarz s x y

theorem full_schwarz {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    (∑ i, x i * y i)^2 ≤ ‖x‖^2 * ‖y‖^2 ∧ |∑ i, x i * y i| ≤ ‖x‖ * ‖y‖ := by
  have hh : (∑ i, x i * y i)^2 ≤ ‖x‖^2 * ‖y‖^2 := by
    rw [(Background.euclidean x y).1,(Background.euclidean y x).1]
    exact Background.schwarz Finset.univ x y
  exact ⟨hh,le_of_sq_le_sq (by rwa [sq_abs,mul_pow]) (by positivity)⟩

theorem matrix_product {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) :
    (∑ i, ∑ j, (A*B) i j ^ 2) ≤ (∑ i, ∑ k, A i k ^ 2) * (∑ k, ∑ j, B k j ^ 2) := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      exact Background.schwarz Finset.univ (A i) (fun k => B k j)
    _ = _ := by
      rw [Finset.sum_comm (f := fun k j => B k j ^ 2),Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

end Schwarz

theorem smooth_transition :
    ContDiff ℝ ∞ Real.smoothTransition ∧ Monotone Real.smoothTransition ∧
      ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0:ℝ) 1 ∧
        (x ≤ 0 → Real.smoothTransition x = 0) ∧ (1 ≤ x → Real.smoothTransition x = 1) :=
  ⟨Real.smoothTransition.contDiff,Real.smoothTransition.monotone,
    fun x => ⟨⟨Real.smoothTransition.nonneg x,Real.smoothTransition.le_one x⟩,
      Real.smoothTransition.zero_of_nonpos,Real.smoothTransition.one_of_one_le⟩⟩

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {F G : ℝ → E}

omit [NormedSpace ℝ E] in
theorem interval_integrable (hab : a ≤ b) (hG : ContinuousOn G (Icc a b)) :
    IntervalIntegrable G volume a b :=
  hG.intervalIntegrable_of_Icc hab

omit [NormedSpace ℝ E] in
theorem primitive_measurable {U : Set ℝ} (ho : IsOpen U) (hf : ∀ x ∈ U, ContinuousAt F x)
    (hb : b ∈ U) : StronglyMeasurableAtFilter F (𝓝 b) volume :=
  ContinuousAt.stronglyMeasurableAtFilter ho hf b hb

variable [CompleteSpace E]

theorem right_increment (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hi : IntervalIntegrable G volume a b)
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt F (G x) (Ioi x) x) :
    (∫ x in a..b, G x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hc hd hi

theorem increment (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hi : IntervalIntegrable G volume a b) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) :
    (∫ x in a..b, G x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi

theorem primitive_derivative (hi : IntervalIntegrable F volume a b)
    (hm : StronglyMeasurableAtFilter F (𝓝 b) volume) (hc : ContinuousAt F b) :
    HasDerivAt (fun u => ∫ x in a..u, F x) (F b) b :=
  intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem continuous_primitive (a b : ℝ) (hf : Continuous F) :
    HasDerivAt (fun u => ∫ x in a..u, F x) (F b) b :=
  primitive_derivative (hf.intervalIntegrable a b) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

end Time
end Curvature.Bel.Cutoff
