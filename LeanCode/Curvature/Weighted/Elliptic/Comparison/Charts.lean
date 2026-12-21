import Curvature.Weighted.Elliptic.Comparison.Basis
import Curvature.Weighted.Elliptic.Norms
import Curvature.Green.Comparison.Basic

/-!
# Pointwise comparison for all real tensor types

For `st:fm016-2:weighted-source` the bounds are valid at every
point of the stated part of the chart. The array length includes
all upper and lower indices, also when there are no indices.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ,X)
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ


open Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {c : OpenPartialHomeomorph M X}
    {a b : ℕ} {E : Set M} {Λ : ℝ} {x : X}

omit [IsManifold I ∞ M] in
theorem components_apply (hc : c ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ c.source)
    (T : Tensor.Field X M a b) :
    components c T (c p) =
      WithLp.toLp 2 (Tensor.components (coordinateBasis hc hp Initial.basis) a b (T p)) := by
  ext i
  exact Tensor.inChart_apply Initial.basis hc hp T i.1 i.2

theorem tensor_comparison_sq (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (h : Green.Comparison g c E Λ) (hx : x ∈ c '' E) (T : Tensor.Field X M a b) :
    Λ⁻¹ ^ (a+b) * ‖components c T x‖^2 ≤ hg.tensorNorm (T (c.symm x))^2 ∧
      hg.tensorNorm (T (c.symm x))^2 ≤ Λ ^ (a+b) * ‖components c T x‖^2 := by
  obtain ⟨p,hp,rfl⟩ := hx
  letI := tangent_finite I p
  let P := (differential hc (h.source hp)).symm.toLinearEquiv
  have hh (v : X) : Λ⁻¹ * ‖v‖^2 ≤ hg.flat p (P v) (P v) ∧
      hg.flat p (P v) (P v) ≤ Λ * ‖v‖^2 := by
    have H := h.bound _ (mem_image_of_mem c hp) v
    rw [coefficients_apply hc (h.source hp)] at H
    exact H
  have H := Comparison.compare_sq (L := hg.flat p) P (hg.symm p)
    (inv_pos.mpr h.positive) ((inv_le_one_of_one_le₀ h.one).trans h.one) hh (T p)
  rw [components_apply hc (h.source hp),c.left_inv (h.source hp),
    Bochner.tensorNorm_sq,pow_add,pow_add]
  rw [inv_inv] at H
  exact H

theorem tensor_comparison (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (h : Green.Comparison g c E Λ) (hx : x ∈ c '' E) (T : Tensor.Field X M a b) :
    Λ ^ (-((↑(a+b) : ℝ)/2)) * ‖components c T x‖ ≤ hg.tensorNorm (T (c.symm x)) ∧
      hg.tensorNorm (T (c.symm x)) ≤ Λ ^ ((↑(a+b) : ℝ)/2) * ‖components c T x‖ := by
  have hΛ := h.positive
  obtain ⟨hl,hu⟩ := tensor_comparison_sq hg hc h hx T
  rw [Real.rpow_neg hΛ.le,Real.rpow_div_two_eq_sqrt _ hΛ.le,Real.rpow_natCast]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,inv_pow,pow_right_comm,Real.sq_sqrt hΛ.le,← inv_pow]
    exact hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,pow_right_comm,Real.sq_sqrt hΛ.le]
    exact hu

variable [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {hg : IsRiemannian I g} (A : AtlasData hg)

theorem AtlasData.volume_bounds (q : A.Index) (hx : x ∈ (A.chart q).target) :
    A.Λ ^ (-(3/2:ℝ)) ≤
      (MetricCoordinates.fromAtlas (A.atlas q)).density e₀ g x ∧
    (MetricCoordinates.fromAtlas (A.atlas q)).density e₀ g x ≤ A.Λ ^ (3/2:ℝ) := by
  rw [Harmonic.density_eq_sqrt_det hg (A.atlas q) hx]
  exact (A.comparison q).density hg (A.atlas q) ⟨_,(A.chart q).map_target hx,
    (A.chart q).right_inv hx⟩

end Curvature.Weighted.Elliptic
