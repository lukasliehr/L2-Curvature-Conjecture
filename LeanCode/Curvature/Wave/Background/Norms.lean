import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hilbert norms and compactness used for wave estimates

Part 4, Remark 18.1 (`st:wave:background`), compact balls, calculus (c), (f)
and products (c). The product estimate is on a.e. strongly measurable
representatives. The Hilbert inner product is also stated with the
arguments reversed for the first-linear convention.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace Curvature.Wave

theorem compact_ball_subsequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (z : E) (r : ℝ) :
    IsCompact (closedBall z r) ∧
    ∀ x : ℕ → E, (∀ n, x n ∈ closedBall z r) →
      ∃ y ∈ closedBall z r, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) :=
  ⟨isCompact_closedBall _ _, fun _ hx ↦ (isCompact_closedBall _ _).tendsto_subseq hx⟩

theorem uniform_on_compact {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompactSpace X]
    {f : X → Y} (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

theorem complete_interval_curves (E : Type*) [NormedAddCommGroup E] [CompleteSpace E]
    (a b : ℝ) : CompleteSpace C(Icc a b, E) ∧
      ∀ f : C(Icc a b, E), ‖f‖ = ⨆ t, ‖f t‖ :=
  ⟨(ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) E).completeSpace,
    ContinuousMap.norm_eq_iSup_norm⟩

theorem linear_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} (h : Function.Injective A) :
    Function.Surjective A := LinearMap.surjective_of_injective h

theorem pairing_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u v : E) : ‖⟪u, v⟫_𝕜‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm u v

theorem finite_pairing_bound {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |∑ i, u i * v i| ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h := pairing_bound (𝕜 := ℝ) y x
  rw [mul_comm] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq, x, y,
    dotProduct, Real.norm_eq_abs] using h

section Hilbert

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure X}

/-- Products of the lengths of square-integrable representatives obey the
real class estimate. The two targets may differ. -/
theorem square_integrable_pair {u : X → E} {v : X → F}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) μ ∧ Integrable (fun x ↦ ‖v x‖ ^ 2) μ ∧
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ ∧
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  obtain ⟨hm, _, hb⟩ := holder_norm_mul_norm
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) hu hv
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.1).mp hu,
    (memLp_two_iff_integrable_sq_norm hv.1).mp hv, memLp_one_iff_integrable.mp hm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hm.1] at hb
  simpa [norm_mul] using hb

theorem L2_structure (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (μ : Measure X) :
    CompleteSpace (Lp E 2 μ) ∧
    ∀ u v : Lp E 2 μ, ⟪u, v⟫_𝕜 = (∫ x, ⟪u x, v x⟫_𝕜 ∂μ) ∧
      ⟪v, u⟫_𝕜 = ∫ x, ⟪v x, u x⟫_𝕜 ∂μ :=
  ⟨inferInstance, fun u v ↦ ⟨L2.inner_def u v, L2.inner_def v u⟩⟩

end Hilbert

end Curvature.Wave
