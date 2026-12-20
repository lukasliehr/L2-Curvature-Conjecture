import Curvature.DivCurl.Assembly.Norms

/-!
# Continuity of spatial tensor lengths

For Corollary 135.9, `lem:divcurl:spacetime`, a fixed chart suffices
near each point. We expand the full contraction with the inverse metric
in this chart. No continuous choice of orthonormal basis is required.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ, E)

namespace IsRiemannian

variable {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {s : ℕ} (b : Basis ι ℝ E) {χ : OpenPartialHomeomorph M E}
    {A : Tensor.Field E M 0 s}

theorem continuousOn_covariantNorm_chart (hχ : χ ∈ maximalAtlas I ∞ M)
    {W : Set E} (hW : W ⊆ χ.target)
    (hA : ∀ i j, ContinuousOn (Tensor.inChart b χ A i j) W) :
    ContinuousOn (fun x => hg.tensorNorm (A (χ.symm x))) W := by
  let c (i : Tensor.Index ι 0 s) := Tensor.inChart b χ A i.1 i.2
  let H (x : E) := (Chart.gram (coefficients χ g x) b)⁻¹
  let q (x : E) := ∑ i : Tensor.Index ι 0 s, ∑ j : Tensor.Index ι 0 s,
    c i x * c j x * ∏ l, H x (i.2 l) (j.2 l)
  have hc : ContinuousOn q W := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hA i.1 i.2).mul (hA j.1 j.2)).mul ?_
    exact continuousOn_finsetProd _ fun l _ =>
      ((hg.chart_metric hχ).smooth_inverse_entry b (i.2 l) (j.2 l)).continuousOn.mono hW
  refine hc.sqrt.congr ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn (hW hx)
  let B := coordinateBasis hχ hp b
  dsimp only
  rw [χ.left_inv hp, tensorNorm, Tensor.metricNorm,
    Tensor.metricPair_expansion (hg.flat p) B]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [c, H, Tensor.inChart_apply b hχ hp, Tensor.metricPair_basis, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, Tensor.inverse_entry B (hg.flat p) (hg.symm p), B,
    hg.gram_in_chart hχ hp b]

theorem continuous_covariantNorm (hA : Tensor.RegularOn b ∞ A univ) :
    Continuous (fun p => hg.tensorNorm (A p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let χ := chartAt E p
  have hp : p ∈ χ.source := mem_chart_source E p
  have hc : ContinuousOn (fun x => hg.tensorNorm (A (χ.symm x))) χ.target :=
    hg.continuousOn_covariantNorm_chart b (chart_mem_maximalAtlas p) Subset.rfl
      (fun i j => by simpa using (hA χ (chart_mem_maximalAtlas p) i j).continuousOn)
  have he := hc.comp χ.continuousOn χ.mapsTo
  exact ((he.congr (g := fun y => hg.tensorNorm (A y))
    (fun y hy => congrArg (fun z => hg.tensorNorm (A z)) (χ.left_inv hy).symm)) p hp).continuousAt
      (χ.open_source.mem_nhds hp)

end IsRiemannian

namespace DivCurl.MaximalVacuum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

theorem continuous_kLength_of_regular (hk : Tensor.RegularOn (finBasis ℝ E) ∞ h.kTensor univ) :
    Continuous h.kLength :=
  h.spatial.continuous_covariantNorm (finBasis ℝ E) hk

theorem continuous_dkLength_of_regular (hk : Tensor.RegularOn (finBasis ℝ E) ∞ h.kTensor univ) :
    Continuous h.dkLength :=
  h.spatial.continuous_covariantNorm (finBasis ℝ E)
    (Tensor.smooth_covariantDerivative h.spatial.toSmoothMetric isOpen_univ hk)

end DivCurl.MaximalVacuum
end Curvature
