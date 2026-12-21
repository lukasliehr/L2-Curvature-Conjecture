import Curvature.Weighted.Elliptic.Source

/-!
# One comparison constant for all metrics on a fixed atlas

For `st:fm016-2:weighted-source`, choose the ratios using only
the original chart supports and weight. The remaining factors
are the uniform ellipticity bound and a half-power per tensor
slot. No choice uses the varying metric or field.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) (Λ γ : ℝ) (B : ℝ≥0∞)

def localCost (q : A.Index) :=
  (A.weight_ratio q (-γ-3/2)).choose * B * ENNReal.ofReal (Λ ^ (3 / (2 * (2:ℝ≥0∞).toReal)))

def arrayCost := 1 + ∑ q, A.localCost Λ γ B q

theorem arrayCost_finite (hb : B < ⊤) : A.arrayCost Λ γ B < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.sum_lt_top.mpr fun q _ =>
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (A.weight_ratio q (-γ-3/2)).choose_spec.1 hb)
      ENNReal.ofReal_lt_top⟩

def sourceCost := A.arrayCost Λ γ 1
theorem sourceCost_ge : 1 ≤ A.sourceCost Λ γ := le_self_add

theorem sourceCost_finite : A.sourceCost Λ γ < ⊤ :=
  A.arrayCost_finite Λ γ 1 ENNReal.one_lt_top

def tensorCost (a b : ℕ) := A.arrayCost Λ γ (ENNReal.ofReal (Λ ^ ((↑(a+b):ℝ)/2)))

theorem tensorCost_finite (a b : ℕ) : A.tensorCost Λ γ a b < ⊤ :=
  A.arrayCost_finite Λ γ _ ENNReal.ofReal_lt_top

end CoreAtlas

namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) (γ : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → ℝ} {B : ℝ≥0∞} (hb : B < ⊤)
    {v : A.Index → X → E}
    (hv : ∀ q, ∀ x ∈ (A.chart q).target, Ratio B ‖v q x‖ₑ ‖f ((A.chart q).symm x)‖ₑ)

include hb hv in
theorem local_ratio (q : A.Index) :
    Ratio (A.localCost A.Λ γ B q) (A.chartSize γ q (v q)) (eLpNorm (A.summand γ q f) 2 A.μ) := by
  have hs := (A.comparison q).scalar hg (A.atlas q)
    (A.chart q).open_source.measurableSet.nullMeasurableSet (A.summand γ q f) 2
  rw [(A.chart q).image_source_eq_target] at hs
  rw [← A.summand_size γ q f,CoreAtlas.localCost]
  refine Ratio.trans ?_ ⟨hs.2,hs.1⟩
  have hh := (A.weight_ratio q (-γ-3/2)).choose_spec
  refine Ratio.lp (ENNReal.mul_lt_top hh.1 hb) ?_
  filter_upwards [ae_restrict_mem (A.chart q).open_target.measurableSet] with x hx
  exact A.weighted_array_ratio γ q hh.2 (hv q) hx

include hb hv in
theorem partition_ratio (hf : AEStronglyMeasurable f A.μ) :
    Ratio (A.arrayCost A.Λ γ B) (A.partitionNorm 0 γ (fun q => A.piece q (v q)))
      (eLpNorm (A.physical γ f) 2 A.μ) := by
  refine Ratio.mono (C := ∑ q, A.localCost A.Λ γ B q) ?_ le_add_self
  constructor
  · rw [Finset.sum_mul]
    exact (A.partition_le γ v).trans (Finset.sum_le_sum fun q _ =>
      (A.local_ratio γ hb hv q).1.trans (mul_le_mul_right (A.summand_le γ f q) _))
  · rw [Finset.sum_mul]
    exact (A.physical_le γ hf).trans (Finset.sum_le_sum fun q _ =>
      (A.local_ratio γ hb hv q).2.trans (mul_le_mul_right (A.chartSize_le γ v q) _))

theorem source_ratio {u : M → ℝ} (hu : AEStronglyMeasurable u A.μ) :
    Ratio (A.sourceCost A.Λ γ) (A.scalarNorm 0 γ u)
      (eLpNorm (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ) :=
  A.partition_ratio γ (v := fun q => u ∘ (A.chart q).symm) ENNReal.one_lt_top
    (fun _ _ _ => by simp [Ratio]) hu

theorem source_bound {u : M → ℝ} (hu : AEStronglyMeasurable u A.μ) :
    A.scalarNorm 0 γ u ≤ A.sourceCost A.Λ γ *
      eLpNorm (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ := (A.source_ratio γ hu).1

theorem source_reverse {u : M → ℝ} (hu : AEStronglyMeasurable u A.μ) :
    eLpNorm (fun p => A.w p ^ (-γ-3/2) * u p) 2 A.μ ≤
      A.sourceCost A.Λ γ * A.scalarNorm 0 γ u := (A.source_ratio γ hu).2

theorem tensor_ratio {a b : ℕ} {T : Tensor.Field X M a b} (ht : MeasTensor T) :
    Ratio (A.tensorCost A.Λ γ a b) (A.tensorNorm 0 γ T) (A.geometric γ T) := by
  refine A.partition_ratio γ (v := fun q => components (A.chart q) T)
    (B := ENNReal.ofReal (A.Λ ^ ((↑(a+b):ℝ)/2))) ENNReal.ofReal_lt_top ?_
    (tensorNorm_measurable hg ht)
  intro q x hx
  exact components_ratio hg (A.atlas q) (A.comparison q)
    ⟨_,(A.chart q).map_target hx,(A.chart q).right_inv hx⟩ T

end AtlasData
end Curvature.Weighted.Elliptic
