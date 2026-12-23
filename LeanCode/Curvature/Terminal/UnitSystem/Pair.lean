import Curvature.DivCurl.LeafRecovery.Low
import Curvature.Terminal.UnitSystem.Bound
import Curvature.Terminal.UnitSystem.ChartConstraints
import Curvature.Weighted.Anchored.Arrays

/-!
# The coordinate pair of a slice as a datum of the extension theorem

For `st:terminal-all:extension`. A chart of a maximal vacuum slice whose
target contains the closed unit ball gives an admissible Cartesian pair
on its whole target. The unweighted norms of the pair use the Euclidean
length of all nine entries and are at most the component sums of
`st:terminal-all:setting`.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum)
open Extension.Classical (Data Sym Matrix3 matrixField entries eSym entries_e unitBall_subset
  finite_ball_data map_local map_weak multiNorm multiSq termNorm term multiplier)
open Terminal.Cap (symmetricField symmetricField_smooth unweighted_matrix)
open Weighted (LocalSobolev unweightedNorm weightedNorm weightedPartial normSq JetIndex derivative
  derivative_unique vol)
local notation "I" => 𝓘(ℝ,X)

local instance : InnerProductSpace ℝ Block := Harmonic.InteriorHessian.frobeniusInner 3

/-- The Euclidean square sum over the entries is at most their sum. -/
theorem array_bound {Ω : Weighted.Region} {s : ℕ} {A : X → Block} (ha : LocalSobolev Ω s A) :
    unweightedNorm Ω s A ≤ ∑ i : Pair, unweightedNorm Ω s (fun x => matrix A x i) := by
  have hs : unweightedNorm Ω s A ^ 2 =
      ∑ i : Pair, unweightedNorm Ω s (fun x => matrix A x i) ^ 2 := by
    simp only [Weighted.unweightedNorm_sq]
    rw [Weighted.unweightedSq_coordinates Weighted.Anchored.matrixBasis ha]
    rfl
  have hl : ∑ i : Pair, unweightedNorm Ω s (fun x => matrix A x i) ^ 2 ≤
      (∑ i : Pair, unweightedNorm Ω s (fun x => matrix A x i)) ^ 2 := by
    rw [sq (∑ i : Pair, unweightedNorm Ω s (fun x => matrix A x i)),Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_right (Finset.single_le_sum
      (f := fun i => unweightedNorm Ω s (fun x => matrix A x i)) (fun _ _ => zero_le)
      (Finset.mem_univ i)) _
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (hs.trans_le hl)

section Matrices

variable {Ω : Weighted.Region} {s : ℕ} {u : X → Sym}

/-- The inclusion of the symmetric matrices, an isometry for the
Frobenius norm. -/
def inclusion : Sym →L[ℝ] Matrix3 := entries.toLinearMap.toContinuousLinearMap.comp Sym.subtypeL

theorem inclusion_norm (z : Sym) : ‖inclusion z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (frobenius_norm_sq (inclusion z)).trans
    (Extension.Classical.matrix_length_sq z.val).symm

theorem matrix_local (hu : LocalSobolev Ω s u) : LocalSobolev Ω s (matrixField u) :=
  ⟨map_local inclusion hu.localL2,fun α =>
    ⟨_,map_local inclusion (hu.derivative_local α),map_weak inclusion hu α⟩⟩

theorem derivative_matrix (hu : LocalSobolev Ω s u) (α : JetIndex s) :
    ∀ᵐ x ∂vol Ω, ‖derivative Ω α.val u x‖ = ‖derivative Ω α.val (matrixField u) x‖ := by
  filter_upwards [derivative_unique (map_weak inclusion hu α)] with x hx
  exact (inclusion_norm _).symm.trans (congrArg norm hx).symm

/-- Both weighted square sums see only the matrix entries. -/
theorem weighted_matrix (hu : LocalSobolev Ω s u) (δ : ℝ) :
    multiNorm Ω s δ u = multiNorm Ω s δ (matrixField u) ∧
      weightedNorm Ω s δ u = weightedNorm Ω s δ (matrixField u) := by
  constructor
  · unfold multiNorm multiSq
    refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_)
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [derivative_matrix hu α] with x hx
    rw [term,term,norm_smul,norm_smul,hx]
  · unfold weightedNorm normSq
    refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) ?_)
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [derivative_matrix hu α] with x hx
    rw [weightedPartial,weightedPartial,norm_smul,norm_smul,hx]

end Matrices

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    {χ : OpenPartialHomeomorph M X}

/-- Maximality, the momentum equation and the scalar equation of the slice. -/
theorem slice_constraints : Initial.Constraints h.spatial h.k :=
  fun x => ⟨h.trace_initial x,h.initial_divergence x,h.scalar_eq_kLength_sq x⟩

theorem slice_regular : Atlas.SmoothEntries Initial.basis h.k :=
  (Tensor.regularOn_ofFormField_iff _).mp (h.k_smooth Initial.basis)

variable (hχ : χ ∈ maximalAtlas I ∞ M) (ht : closedBall (0:X) 1 ⊆ χ.target)

/-- The admissible pair of a chart, on the entire chart target. -/
def pair : Data where
  domain := ⟨χ.target,χ.open_target⟩
  contains := ht
  g := symmetricField (metric (g := g) (j := j) χ) (coordinate_symmetric h.spatial.symm χ)
  k := symmetricField (second h χ) (coordinate_symmetric h.second_symmetric χ)
  g_smooth := symmetricField_smooth _ (chart_data h χ hχ).metric
  k_smooth := symmetricField_smooth _ (chart_data h χ hχ).second
  positive := (chart_data h χ hχ).positive
  trace_zero := fun _ hx => (coordinate_constraints h.spatial (slice_regular h)
    h.second_symmetric hχ (slice_constraints h) (ht (unitBall_subset hx))).1
  div_zero := fun _ hx => (coordinate_constraints h.spatial (slice_regular h)
    h.second_symmetric hχ (slice_constraints h) (ht (unitBall_subset hx))).2.1
  scalar := fun _ hx => (coordinate_constraints h.spatial (slice_regular h)
    h.second_symmetric hχ (slice_constraints h) (ht (unitBall_subset hx))).2.2

theorem pair_metric : matrixField (pair h hχ ht).g = metric (g := g) (j := j) χ := rfl

theorem pair_second : matrixField (pair h hχ ht).k = second h χ := rfl

/-- The input norm of the extension theorem at order `m` is at most the
component sum of the coordinate pair on the unit ball. -/
theorem input_size (d : Data) (m : ℕ) :
    d.D m ≤ size (matrixField d.g) (matrixField d.k) 1 m := by
  have hg := (finite_ball_data d.contains d.perturbation_smooth (m+2)).1
  have hk := (finite_ball_data d.contains d.k_smooth (m+1)).1
  have hd : matrixField d.perturbation = matrixField d.g - 1 := by
    funext x
    change entries ((d.g x).val - eSym.val) = entries (d.g x).val - 1
    rw [map_sub]
    exact congrArg (entries (d.g x).val - ·) entries_e
  refine add_le_add ((unweighted_matrix hg).trans_le ?_) ((unweighted_matrix hk).trans_le ?_)
  · have hm := matrix_local hg
    rw [hd] at hm ⊢
    exact array_bound hm
  · exact array_bound (matrix_local hk)

end Curvature.Terminal.UnitSystem
