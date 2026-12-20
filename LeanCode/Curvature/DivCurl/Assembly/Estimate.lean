import Curvature.DivCurl.Assembly.Classes
import Curvature.DivCurl.CompactParts

/-!
# The div–curl bound on actual hypersurface fields

Corollary 135.9, `lem:divcurl:spacetime`. The real weighted estimates and
extended global estimates use one and the same metric and completed volume.
Only the second form has an a priori global finiteness hypothesis.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

local notation "I" => 𝓘(ℝ, E)

/-- Multiplication by a signed compact weight is compatible with taking
the norm of the tensor. -/
theorem tensorLp_weight {r s : ℕ} (p : ℝ≥0∞) (ψ : M → ℝ) (A : Tensor.Field E M r s) :
    h.spatial.tensorLp b p univ (fun x => ψ x • A x) =
      eLpNorm (fun x => ψ x * h.spatial.tensorNorm (A x)) p (h.spatial.spatialVolume b) := by
  rw [IsRiemannian.tensorLp, IsRiemannian.scalarLp_univ]
  refine Eq.trans ?_ (eLpNorm_norm _)
  congr 1
  funext x
  obtain ⟨B, hB⟩ := h.spatial.exists_ortho x
  have he := (Tensor.metricNorm_properties (L := h.spatial.flat x) (b := B)
    (fun i j => hB i j) (A x) (A x) (ψ x)).2.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ h.spatial.tensorNorm (A x)
    from Real.sqrt_nonneg _)]
  exact he

/-- Both conclusions of Corollary 135.9. The last two real norm bounds
are recorded with the four underlying L² memberships. -/
structure SpacetimeEstimate : Prop where
  global_bound :
    h.spatial.tensorLp b 2 univ h.dkTensor + h.spatial.tensorLp b 4 univ h.kTensor ^ 2 +
      h.spatial.tensorLp b 2 univ h.ricciTensor ≤ 4 * h.spatial.scalarLp b 2 univ h.ambientLength
  relaxed :
    4 * h.spatial.scalarLp b 2 univ h.ambientLength ≤
      11 * h.spatial.scalarLp b 2 univ h.ambientLength
  compact : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ →
    CompactEstimate (X := h.spatial.spatialSpace b) (h.spatial.spatialVolume b)
      h.kLength h.dkLength h.ambientLength ψ (h.spatial.differentialNorm ψ)

variable [T2Space M]

theorem spacetime_of_bounds (c : h.spatial.CutoffSequence) (hK : h.kMemL2 b)
    {V : ∀ p : M, TangentSpace I p} (hV : ContMDiff I (I).tangent 1 (T% V))
    (hnorm : ∀ p, Real.sqrt (inducedField I J j g p (V p) (V p)) ≤ h.kLength p * h.dkLength p)
    (hdiv : ∀ p, h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      h.spatial.divergence V p + 5 / 8 * h.ambientLength p ^ 2)
    (hRic : ∀ p, |h.ricciLength p| ≤ |h.ambientLength p| / 2 + h.kLength p ^ 2) :
    h.SpacetimeEstimate b := by
  have hcompact (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hc : HasCompactSupport ψ) :=
    compact_estimate_of_current h.spatial b h.continuous_kLength h.continuous_dkLength
      h.continuous_ambientLength hV hnorm hdiv hψ hc
  obtain ⟨h₁, h₂⟩ := cutoff_estimate h.spatial b c h.continuous_kLength
    h.continuous_dkLength h.continuous_ambientLength ((h.kMemL2_iff_finite b).mp hK)
    hRic hcompact
  exact ⟨h₁, h₂, hcompact⟩

end Curvature.DivCurl.MaximalVacuum
