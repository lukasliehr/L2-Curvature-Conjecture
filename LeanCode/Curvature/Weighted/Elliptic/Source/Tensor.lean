import Curvature.Weighted.Elliptic.Source.Scalar
import Curvature.Weighted.Elliptic.Comparison.Measurable

/-!
# Weighted comparison for arbitrary mixed tensor fields

The geometric norm and the Euclidean component norm differ by at
most a half-power of the comparison constant per tensor slot. This
comparison is made in the supplied atlas for the partition norm.
For local membership we use a fresh constant on each compact
subset of an arbitrary compatible chart.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {a b : ℕ} {T : Tensor.Field X M a b}

theorem components_ratio (hg : IsRiemannian I g) {c : OpenPartialHomeomorph M X}
    (hc : c ∈ maximalAtlas I ∞ M) {U : Set M} {Λ : ℝ} (h : Green.Comparison g c U Λ)
    {x : X} (hx : x ∈ c '' U) (T : Tensor.Field X M a b) :
    Ratio (ENNReal.ofReal (Λ ^ ((↑(a+b):ℝ)/2))) ‖components c T x‖ₑ
      ‖hg.tensorNorm (T (c.symm x))‖ₑ := by
  obtain ⟨hl,hu⟩ := tensor_comparison hg hc h hx T
  rw [Real.rpow_neg h.positive.le] at hl
  have hp := Real.rpow_pos_of_pos h.positive ((↑(a+b):ℝ)/2)
  rw [← ofReal_norm,Real.enorm_of_nonneg (show 0 ≤ hg.tensorNorm (T (c.symm x)) from Real.sqrt_nonneg _)]
  exact Ratio.real hp.le ((inv_mul_le_iff₀ hp).mp hl) hu

namespace AtlasData

variable [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) (γ : ℝ)

def geometric (T : Tensor.Field X M a b) :=
  eLpNorm (fun p => A.w p ^ (-γ-3/2) * hg.tensorNorm (T p)) 2 A.μ

theorem tensor_comparison (a b : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ⊤ ∧ ∀ {T : Tensor.Field X M a b}, MeasTensor T →
      A.tensorNorm 0 γ T ≤ C * A.geometric γ T ∧
        A.geometric γ T ≤ C * A.tensorNorm 0 γ T := by
  obtain ⟨C,hC,hc,h⟩ := A.partition_comparison (E := Components a b) γ
    (ENNReal.ofReal (A.Λ ^ ((↑(a+b):ℝ)/2))) ENNReal.ofReal_lt_top
  refine ⟨C,hC,hc,fun {T} hT => h (v := fun q => components (A.chart q) T)
    (tensorNorm_measurable hg hT) ?_⟩
  intro q x hx
  exact components_ratio hg (A.atlas q) (A.comparison q)
    ⟨_,(A.chart q).map_target hx,(A.chart q).right_inv hx⟩ T

theorem tensor_finite (ht : MeasTensor T) :
    A.tensorNorm 0 γ T < ⊤ ↔ A.geometric γ T < ⊤ := by
  obtain ⟨C,_,hc,h⟩ := A.tensor_comparison γ a b
  exact Ratio.finite (h ht) hc

theorem tensor_local (ht : MeasTensor T) (h : A.tensorNorm 0 γ T < ⊤) :
    LocalTensor 0 T := by
  intro c hc
  rw [localSobolev_zero]
  intro K hs hK
  refine ⟨(ht c hc).mono_measure (Measure.restrict_mono_set _ hs),?_⟩
  have hk := hK.image_of_continuousOn (c.continuousOn_symm.mono hs)
  have hu : c.symm '' K ⊆ c.source := image_subset_iff.mpr fun _ hx => c.map_target (hs hx)
  obtain ⟨Λ,hΛ⟩ := Green.Comparison.of_compact hg hc hk hu
  let f (p : M) := hg.tensorNorm (T p)
  have h₁ : eLpNorm (f ∘ c.symm) 2 (volume.restrict K) < ⊤ :=
    A.compact_pull γ hc ((A.tensor_finite γ ht).mp h) hs hK
  refine (Ratio.lp (C := ENNReal.ofReal (Λ ^ ((↑(a+b):ℝ)/2)))
    ENNReal.ofReal_lt_top ?_).finite ENNReal.ofReal_lt_top |>.mpr h₁
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact components_ratio hg hc hΛ (show x ∈ c '' (c.symm '' K) from ⟨_,mem_image_of_mem _ hx,c.right_inv (hs hx)⟩) T

theorem tensor_mem_iff (ht : MeasTensor T) :
    A.MemTensor 0 γ T ↔ MemLp (fun p => A.w p ^ (-γ-3/2) * hg.tensorNorm (T p)) 2 A.μ :=
  ⟨fun h => ⟨A.physical_measurable γ (tensorNorm_measurable hg ht),
    (A.tensor_finite γ ht).mp h.2⟩,fun h => by
    have hh := (A.tensor_finite γ ht).mpr h.2
    exact ⟨A.tensor_local γ ht hh,hh⟩⟩

end AtlasData
end Curvature.Weighted.Elliptic
