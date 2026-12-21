import Curvature.DivCurl.Assembly
import Curvature.DivCurl.CurvatureUpper

/-!
# Curvature in terms of Ricci and the derivative of the second form

For `lem:divcurl:curvature-by-data` the pointwise lengths are measured
in the same adapted frame. The integrated inequality holds even
when one or both intrinsic terms have infinite norm.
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

theorem curvature_by_data (p : M) :
    h.ambientLength p ≤ 12 * h.ricciLength p + 4 * h.kLength p ^ 2 + 4 * h.dkLength p ∧
    12 * h.ricciLength p + 4 * h.kLength p ^ 2 + 4 * h.dkLength p ≤
      19 * (h.ricciLength p + h.dkLength p) := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  have H := (h.components b).1
  rw [h.ambientLength_frame b,h.ricciLength_frame b,h.kLength_frame b,h.dkLength_frame b]
  exact ⟨H.spacetime_upper (curvature_model h.spatial h.spatial_dim b),
    H.upper_by_data (traces h.spatial b).2⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

theorem curvature_l2_by_data :
    h.spatial.scalarLp b 2 univ h.ambientLength ≤
      19 * (h.spatial.tensorLp b 2 univ h.ricciTensor + h.spatial.tensorLp b 2 univ h.dkTensor) := by
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  let μ := h.spatial.spatialVolume b
  have hh : eLpNorm h.ambientLength 2 μ ≤
      eLpNorm ((19:ℝ) • (h.ricciLength + h.dkLength)) 2 μ := by
    refine eLpNorm_mono fun p => ?_
    have hb := h.curvature_by_data p
    rw [Real.norm_of_nonneg (h.ambientLength_nonneg p),Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact (hb.1.trans hb.2).trans (le_abs_self _)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 19),ENNReal.ofReal_ofNat] at hh
  exact hh.trans (mul_le_mul_right (eLpNorm_add_le
    (h.measurable_ricciLength b).aestronglyMeasurable
    (h.measurable_dkLength b).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)) _)

end Curvature.DivCurl.MaximalVacuum
