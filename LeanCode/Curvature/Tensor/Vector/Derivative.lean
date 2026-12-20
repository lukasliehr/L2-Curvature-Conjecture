import Curvature.Tensor.Vector.Regular
import Curvature.Tensor.Derivative.Regular
import Curvature.Measure.Divergence.Chart

/-!
# Covariant derivative and divergence of a vector tensor

Part 2, Definition 10.22 (`st:geometry:tensor-derivative`) and Lemma 10.23
(`st:geometry:tensor-derivative-props`). The upper-slot correction is
evaluated on a basis expansion of the input vector. It is the usual
Christoffel term. The trace contracts slot zero on each side.
-/

open Filter Module Set IsManifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [Fintype ι] [DecidableEq ι] {χ : OpenPartialHomeomorph M E}
    {X : TangentField E M} {U : Set M} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} (b : Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ, E)

/-- Componentwise identification of the upper-slot correction with
Christoffel applied to the coordinate vector itself. -/
theorem covarAt_ofVector (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hX : MDifferentiableAt I₀ (I₀).tangent (T% X) p)
    (v : TangentSpace I₀ p) (i : Fin 1 → ι) (j : Fin 0 → ι) :
    covarAt b g χ (ofVector X) (χ p) (differential hχ hp v) i j =
      b.dualBasis (i 0) (differential hχ hp (hg.vectorDerivative X p v)) := by
  let L := (b.dualBasis (i 0)).toContinuousLinearMap
  have he : inChart b χ (ofVector X) i j =ᶠ[𝓝 (χ p)] L ∘ vectorCoords χ X := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    exact inChart_ofVector b hχ hy X i j
  have hD : fderiv ℝ (inChart b χ (ofVector X) i j) (χ p) =
      L.comp (fderiv ℝ (vectorCoords χ X) (χ p)) := by
    rw [he.fderiv_eq, fderiv_comp _ L.differentiableAt (differentiableAt_vectorCoords hχ hp hX),
      ContinuousLinearMap.fderiv]
  rw [covarAt_apply, hD, hg.vectorDerivative_inChart hχ hp hX, map_add,
    ← vectorCoords_apply hχ hp X]
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    inChart_ofVector b hχ (χ.map_source hp), Function.update_self]
  apply congrArg₂ (· + ·) rfl
  conv_rhs => rw [← b.sum_repr (vectorCoords χ X (χ p))]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.dualBasis_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- At the given point only differentiability of the vector is needed. -/
theorem covAt_ofVector (hg : SmoothMetric I₀ g)
    (hX : MDifferentiableAt I₀ (I₀).tangent (T% X) p) (v : TangentSpace I₀ p) :
    covAt b hg (ofVector X) p v =
      (vectorEquiv _).symm (hg.vectorDerivative X p v) := by
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  apply (components (preferred b p) 1 0).injective
  funext ij
  obtain ⟨i, j⟩ := ij
  rw [vector_components, covAt, LinearEquiv.apply_symm_apply]
  rw [preferred, dual_coordinateBasis hχ hp]
  exact covarAt_ofVector b hg hχ hp hX v i j

theorem covAlong_ofVector (hg : SmoothMetric I₀ g) (ho : IsOpen U) (hX : SmoothOn X U)
    (Y : TangentField E M) (p : M) (hp : p ∈ U) :
    covAlong b hg Y (ofVector X) p = ofVector (hg.cov Y X) p :=
  covAt_ofVector b hg ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) (Y p)

theorem regularOn_covariantDerivative_ofVector (hg : SmoothMetric I₀ g) (ho : IsOpen U)
    (hX : SmoothOn X U) : RegularOn b ∞ (covariantDerivative b hg (ofVector X)) U :=
  smooth_covariantDerivative hg ho ((smoothOn_ofVector_iff b ho).mpr hX)

theorem vectorFieldEquiv_covAt (hg : SmoothMetric I₀ g) {F : Field E M 1 0}
    (ho : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U) (v : TangentSpace I₀ p) :
    vectorEquiv _ (covAt b hg F p v) = hg.vectorDerivative (vectorFieldEquiv E M F) p v := by
  have hX := (regularOn_vectorFieldEquiv_iff b (k := ∞) (by simp) ho F).mpr hF
  have he := covAt_ofVector b hg ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt
    (by simp)) v
  rw [ofVector_vectorFieldEquiv] at he
  exact (vectorEquiv _).eq_symm_apply.mp he

section Trace

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
    {g' : BilinearField 𝓘(ℝ, E') M} {X' : TangentField E' M}

theorem contract_covariantDerivative_ofVector (b : Basis ι ℝ E')
    (hg : SmoothMetric 𝓘(ℝ, E') g')
    (hX : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E').tangent (T% X') p) :
    scalarEquiv _ (contract 0 0 (covariantDerivative b hg (ofVector X') p)) =
      hg.divergence X' p := by
  apply vector_contraction_trace (preferred b p) _ (hg.vectorDerivative X' p).toLinearMap
  intro v
  rw [covariantDerivative_insert, covAt_ofVector b hg hX]
  rfl

end Trace

end Curvature.Tensor
