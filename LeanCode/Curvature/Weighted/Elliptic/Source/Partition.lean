import Curvature.Weighted.Elliptic.Source.Pieces

/-!
# Summing the partition comparisons

The triangle inequality on the physical side uses the identity
of the smooth partition. In the reverse direction each summand
has size bounded by the size of the original field. Both arguments
use finite sums of extended norms and cover empty subfamilies.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AtlasData hg) (γ : ℝ) (v : A.Index → X → E)

theorem weighted_sum_sq :
    A.partitionNorm 0 γ (fun q => A.piece q (v q)) ^ 2 =
      ∑ q, A.chartSize γ q (v q) ^ 2 := by
  rw [A.partitionNorm_sq,CoreAtlas.partitionSq]
  exact Finset.sum_congr rfl fun q _ => A.weighted_piece_sq γ q _

theorem chartSize_le (q : A.Index) :
    A.chartSize γ q (v q) ≤ A.partitionNorm 0 γ (fun q => A.piece q (v q)) := by
  apply Ratio.square
  rw [A.weighted_sum_sq]
  exact Finset.single_le_sum (f := fun q => A.chartSize γ q (v q) ^ 2)
    (fun _ _ => zero_le) (Finset.mem_univ _)

theorem partition_le :
    A.partitionNorm 0 γ (fun q => A.piece q (v q)) ≤ ∑ q, A.chartSize γ q (v q) := by
  apply Ratio.square
  rw [A.weighted_sum_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le

variable [MeasurableSpace M] [BorelSpace M]

theorem physical_measurable {f : M → ℝ} (hf : AEStronglyMeasurable f A.μ) :
    AEStronglyMeasurable (A.physical γ f) A.μ :=
  ((A.w_smooth.continuous.rpow_const (fun p => Or.inl (A.w_pos p).ne')).aestronglyMeasurable).mul hf

theorem physical_le {f : M → ℝ} (hf : AEStronglyMeasurable f A.μ) :
    eLpNorm (A.physical γ f) 2 A.μ ≤ ∑ q, eLpNorm (A.summand γ q f) 2 A.μ := by
  have he : A.physical γ f = ∑ q, A.summand γ q f := by
    funext p
    rw [Finset.sum_apply]
    simp only [summand,← Finset.sum_mul,A.partition,one_mul]
  rw [he]
  exact eLpNorm_sum_le (fun q _ => (A.smooth q).continuous.aestronglyMeasurable.mul
    (A.physical_measurable γ hf)) (by norm_num)

theorem summand_le (f : M → ℝ) (q : A.Index) :
    eLpNorm (A.summand γ q f) 2 A.μ ≤ eLpNorm (A.physical γ f) 2 A.μ := by
  apply eLpNorm_mono
  intro p
  rw [summand,norm_mul,Real.norm_of_nonneg (A.range q p).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (A.range q p).2

theorem partition_comparison (B : ℝ≥0∞) (hb : B < ⊤) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {v : A.Index → X → E} {f : M → ℝ},
      AEStronglyMeasurable f A.μ →
      (∀ q, ∀ x ∈ (A.chart q).target, Ratio B ‖v q x‖ₑ ‖f ((A.chart q).symm x)‖ₑ) →
      Ratio C (A.partitionNorm 0 γ (fun q => A.piece q (v q))) (eLpNorm (A.physical γ f) 2 A.μ) := by
  choose C hc h using fun q => A.piece_comparison (E := E) γ q B hb
  have hn : (∑ q, C q) < ⊤ := ENNReal.sum_lt_top.mpr fun q _ => hc q
  refine ⟨1 + ∑ q, C q,le_self_add,ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hn⟩,?_⟩
  intro v f hf hv
  refine Ratio.mono (C := ∑ q, C q) ?_ le_add_self
  constructor
  · rw [Finset.sum_mul]
    exact (A.partition_le γ v).trans (Finset.sum_le_sum fun q _ =>
      (h q (v := v q) (f := f) (hv q)).1.trans (mul_le_mul_right (A.summand_le γ f q) _))
  · rw [Finset.sum_mul]
    exact (A.physical_le γ hf).trans (Finset.sum_le_sum fun q _ =>
      (h q (v := v q) (f := f) (hv q)).2.trans (mul_le_mul_right (A.chartSize_le γ v q) _))

theorem scalar_comparison :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {u : M → ℝ}, AEStronglyMeasurable u A.μ →
      A.scalarNorm 0 γ u ≤ C * eLpNorm (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ ∧
      eLpNorm (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ ≤ C * A.scalarNorm 0 γ u := by
  obtain ⟨C,hC,hc,h⟩ := A.partition_comparison (E := ℝ) γ 1 ENNReal.one_lt_top
  refine ⟨C,hC,hc,fun {u} hu => h (v := fun q => u ∘ (A.chart q).symm) hu ?_⟩
  intro q x _
  simp [Ratio]

end Curvature.Weighted.Elliptic.AtlasData
