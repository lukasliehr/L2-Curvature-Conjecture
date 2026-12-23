import Curvature.LeafInverse.Source.Bounds
import Curvature.ReferenceLapse.Differentiated.Chart

/-!
# The leaf equation in the chart with its source bounds

`st:fd172-1:coordinate-source`. The equivalence of the two test identities and the bound of the
coordinate sources, with one constant for all exponents of the text. All terms of the identities
are integrable, since the weak gradient is locally integrable and the tests are bounded.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafInverse
open Elliptic (CZ.D)
open Elliptic.Flat (source exponents exponents_range)
open Green (Covector pair)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable matrix weight)
open GlobalChart (metric)
open Sobolev (HasWeakGradient)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (F : Frame g) (hg : IsRiemannian I g)
    {σ Λ p : ℝ} {f u : M → ℝ} {B : M → X} {q : Covector M} {ψ : X → ℝ}

include hg in
/-- The flux of a locally integrable gradient is locally integrable. -/
theorem flux_locallyIntegrable (hq : LocallyIntegrable (coords z q) volume) :
    LocallyIntegrable (flux z g q) volume := by
  have hG := GlobalChart.riemannian z hg
  have hc : Continuous fun y => euclideanOperator
      (weight (metric g z) y • (matrix (metric g z) y)⁻¹) :=
    ReferenceLapse.operator_continuous fun i j => by
      simp only [Matrix.smul_apply,smul_eq_mul]
      exact (MetricWeights.weight_continuous hG).mul (MetricWeights.inverse_continuous hG i j)
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hm : AEStronglyMeasurable (flux z g q) (volume.restrict K) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] X)).aestronglyMeasurable_comp₂
      hc.aestronglyMeasurable hq.aestronglyMeasurable.restrict
  refine ((hq.integrableOn_isCompact hK).norm.const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))

/-- The pairing with a test is integrable for locally integrable fields. -/
theorem pairing_integrable {Z : X → X} (hZ : LocallyIntegrable Z volume) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) : Integrable (fun y => ∑ a, Z y a * CZ.D a ψ y) volume :=
  integrable_finsetSum _ fun a _ => by
    have hm := component_measurable hZ.aestronglyMeasurable a
    have h := (hZ.mono hm (.of_forall fun y => PiLp.norm_apply_le (Z y) a))
    simpa only [smul_eq_mul,mul_comm] using h.integrable_smul_left_of_hasCompactSupport
      (Elliptic.CZ.D_smooth a hψ).continuous (Elliptic.CZ.D_support a hk)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- `st:fd172-1:coordinate-source` for a metric with `Λ⁻¹ ≤ g ≤ Λ` in the chart. -/
theorem coordinate_source (hΛ : 1 ≤ Λ) (hc : Comparable (metric g z) Λ) (hσ : σ = 0 ∨ σ = 1)
    (hA : σ = 1 → eLpNorm (F.rotationSize hg) 3 (volumeMeasure hg) ≤ 1) (hp : p ∈ exponents)
    (hf : MemLp f (ENNReal.ofReal (source p)) (volumeMeasure hg))
    (hB : MemLp B (ENNReal.ofReal p) (volumeMeasure hg))
    (hu : HasWeakGradient ⊤ (u ∘ z.symm) (coords z q)) :
    (LeafEquation F hg σ q f B ↔ ChartEquation z F hg σ q f B) ∧
    MemLp (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume ∧
    MemLp (fieldSource z F B) (ENNReal.ofReal p) volume ∧
    eLpNorm (scalarSource z F hg σ f B) (ENNReal.ofReal (source p)) volume +
      eLpNorm (fieldSource z F B) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (sourceCost Λ) *
          (eLpNorm f (ENNReal.ofReal (source p)) (volumeMeasure hg) +
            eLpNorm B (ENNReal.ofReal p) (volumeMeasure hg)) ∧
    (∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun y => ∑ a, flux z g q y a * CZ.D a ψ y) volume ∧
      Integrable (fun y => scalarSource z F hg σ f B y * ψ y) volume ∧
      Integrable (fun y => ∑ a, fieldSource z F B y a * CZ.D a ψ y) volume) ∧
    ∀ φ : M → ℝ, Green.Test univ ∞ φ →
      Integrable (pair g q (mvfderiv I φ)) (volumeMeasure hg) ∧
      Integrable (fun x => (f x - σ * ∑ i, F.trace hg i x * B x i) * φ x) (volumeMeasure hg) ∧
      Integrable (fun x => ∑ i, B x i * mvfderiv I φ x (F.e x i)) (volumeMeasure hg) := by
  have hr := exponents_range hp
  have h₁ := (scalarSource_mem z F hg hΛ hc hσ hA hr hf hB).1
  have h₂ := (fieldSource_mem z F hg hΛ hc (by linarith) hB).1
  have h₃ (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
      Integrable (fun y => ∑ a, flux z g q y a * CZ.D a ψ y) volume ∧
      Integrable (fun y => scalarSource z F hg σ f B y * ψ y) volume ∧
      Integrable (fun y => ∑ a, fieldSource z F B y a * CZ.D a ψ y) volume := by
    refine ⟨pairing_integrable (flux_locallyIntegrable z hg (weak_integrable hu)) hψ hk,?_,
      pairing_integrable (h₂.locallyIntegrable (ENNReal.one_le_ofReal.mpr (by linarith))) hψ hk⟩
    have h := h₁.locallyIntegrable (ENNReal.one_le_ofReal.mpr
      (Elliptic.Flat.source_range hr).1.le)
    simpa only [smul_eq_mul,mul_comm] using
      h.integrable_smul_left_of_hasCompactSupport hψ.continuous hk
  refine ⟨leafEquation_iff z F hg σ q f B,h₁,h₂,sources_bound z F hg hΛ hc hσ hA hr hf hB,h₃,
    fun φ hφ => ?_⟩
  obtain ⟨ψ,hψ,hk,rfl⟩ := test_symm z hφ
  obtain ⟨i₁,i₂,i₃⟩ := h₃ ψ hψ hk
  obtain ⟨j₁,j₂,j₃⟩ := test_integrable z F hg σ q f B hψ
  exact ⟨j₁.mpr i₁,j₂.mpr i₂,j₃.mpr i₃⟩

end Curvature.LeafInverse
