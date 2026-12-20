import Curvature.Geometry.MetricDefinitions.Core

/-!
# Rescaling the full contraction norm

`st:fd008-1:tensor-norm`. Scaling the lowering map by r⁻² scales its
inverse by r². The paired expansion counts every slot, including the
empty index sets when the tensor is scalar.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L L' : V ≃ₗ[ℝ] Dual ℝ V} {r a : ℝ} {p q : ℕ}

theorem scaled_sharp (hr : 0 < r)
    (h : ∀ u v, L' u v = (r ^ 2)⁻¹ * L u v) (α : Dual ℝ V) :
    L'.symm α = r ^ 2 • L.symm α := by
  apply L'.injective
  rw [LinearEquiv.apply_symm_apply]
  ext v
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply,
    inv_mul_cancel_left₀ (by positivity)]

variable [FiniteDimensional ℝ V]

theorem metricPair_scale (hr : 0 < r)
    (h : ∀ u v, L' u v = (r ^ 2)⁻¹ * L u v) (F G : Tensor V p q) :
    metricPair L' p q F G = ((r ^ 2)⁻¹ ^ p * (r ^ 2) ^ q) * metricPair L p q F G := by
  let b := finBasis ℝ V
  rw [metricPair_expansion L' b, metricPair_expansion L b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [metricPair_basis, h, scaled_sharp hr h, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem metricNorm_scale (hr : 0 < r) (ha : 0 ≤ a)
    (h : ∀ u v, L' u v = (r ^ 2)⁻¹ * L u v) (F : Tensor V 0 p) :
    metricNorm L' (a • F) = a * r ^ p * metricNorm L F := by
  have he : metricPair L' 0 p (a • F) (a • F) =
      (a * r ^ p) ^ 2 * metricPair L 0 p F F := by
    rw [metricPair_scale hr h, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, pow_zero, one_mul, ← pow_mul, mul_comm 2 p, pow_mul]
    ring
  rw [metricNorm, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rfl

omit [FiniteDimensional ℝ V] in
theorem positive_nondegenerate {B : LinearMap.BilinForm ℝ V}
    (hp : ∀ v, v ≠ 0 → 0 < B v v) : B.Nondegenerate :=
  ⟨fun v hv => by_contra fun h => (hp v h).ne' (hv v),
    fun v hv => by_contra fun h => (hp v h).ne' (hv v)⟩

omit [FiniteDimensional ℝ V] in
theorem positive_rescale {B : LinearMap.BilinForm ℝ V}
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hr : 0 < r) (v : V) (hv : v ≠ 0) :
    0 < ((r ^ 2)⁻¹ • B) v v :=
  mul_pos (inv_pos.mpr (pow_pos hr _)) (hp v hv)

/-- Direct specialization to a positive symmetric form and its positive
multiple. The same identity also holds for nonsymmetric forms whenever
both lowering maps are invertible. -/
theorem covariant_norm_rescale (B : LinearMap.BilinForm ℝ V)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hr : 0 < r) (ha : 0 ≤ a) (F : Tensor V 0 p) :
    metricNorm (((r ^ 2)⁻¹ • B).toDual (positive_nondegenerate (positive_rescale hp hr))) (a • F) =
      a * r ^ p * metricNorm (B.toDual (positive_nondegenerate hp)) F :=
  metricNorm_scale hr ha (fun _ _ => rfl) _

end Curvature.Tensor
