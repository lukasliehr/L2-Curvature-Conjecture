import Curvature.Geometry.Background.Calculus
import Curvature.Geometry.Background.Manifold
import Curvature.LinearAlgebra.Determinant
import Curvature.LinearAlgebra.Diagonal
import Curvature.Measure.GeometryBackground
import Curvature.Analysis.Partition
import Curvature.Optical.Background
import Curvature.Parabolic.Background

/-!
# Remaining linear algebra and topology for the geometry

Remark 10.1 (`st:geometry:background`). The ledger maps the other clauses
to the calculus, atlas, integral, finite Hölder, contraction, inverse,
and partition lemmas used throughout the project.
-/

open Filter Module Set Topology

namespace Curvature.GeometryBackground

theorem quadratic_diagonal {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : QuadraticForm ℝ E) :
    ∃ w : Fin (finrank ℝ E) → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) :=
  QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q

theorem negative_count {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {Q : QuadraticForm ℝ E} {w : ι → ℝ}
    (h : QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w)) :
    sigNeg Q = {i | w i < 0}.ncard :=
  QuadraticForm.sigNeg_of_equiv_weightedSumSquares h

theorem matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A⁻¹ = A.det⁻¹ • A.adjugate ∧ (A.det ≠ 0 → A⁻¹ * A = 1 ∧ A * A⁻¹ = 1) := by
  refine ⟨by rw [Matrix.inv_def, Ring.inverse_eq_inv], fun h => ?_⟩
  exact ⟨Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)⟩

theorem compact_criterion {X : Type*} [UniformSpace X] (K : Set X) :
    IsCompact K ↔ TotallyBounded K ∧ IsComplete K := isCompact_iff_totallyBounded_isComplete

theorem closed_complete {X : Type*} [UniformSpace X] [CompleteSpace X] {K : Set X}
    (hK : IsClosed K) : IsComplete K := hK.isComplete

theorem compact_bounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {K : Set X}
    (hc : IsClosed K) (hb : Bornology.IsBounded K) : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded hc hb

theorem seq_limit {X Y : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : X} {y : Y} :
    Tendsto f (𝓝 x) (𝓝 y) ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 y) :=
  tendsto_nhds_iff_seq_tendsto

theorem compact_cover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : Continuous f)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (h : K ⊆ ⋃ i, U i) :
    IsCompact (f '' K) ∧ ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i :=
  ⟨hK.image hf, hK.elim_finite_subcover U hU h⟩

end Curvature.GeometryBackground
