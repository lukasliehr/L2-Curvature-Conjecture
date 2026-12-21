import Curvature.Harmonic.Buffered.Coordinates
import Curvature.Harmonic.Finish.Density

/-!
# The two tensor ranks in a buffered harmonic chart

For `st:fd036-1:buffered-chart-bounds` identify the Euclidean arrays
of the form and of its covariant derivative with the indexed component
tuples. The two comparison factors are the rank-two and rank-three
instances at ellipticity two.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

def components {m : ℕ} (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (F : Tensor.Field X M 0 m) : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 m) :=
  WithLp.toLp 2 (Tensor.components (coordinateBasis hχ hp b₀) 0 m (F p))

include hχ

theorem form_norm (hp : p ∈ χ.source) (k : BilinearField I M) :
    ‖metricMatrix χ k (χ p)‖ = ‖components hχ hp (Tensor.ofFormField k)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := (Tensor.inChart_apply b₀ hχ hp (Tensor.ofFormField k) Fin.elim0 ![i,j]).symm
  rw [Tensor.inChart_ofFormField b₀ hχ k _ _ (χ.map_source hp)] at he
  have hh (a : Fin 3) : b₀ a = axis a := RicciCoordinates.basis_apply a
  rw [hh,hh] at he
  exact congrArg (· ^ 2) he.symm

omit [IsManifold I ∞ M] in
theorem derivative_norm (hp : p ∈ χ.source) (F : Tensor.Field X M 0 3) :
    ‖entries χ F (χ p)‖ = ‖components hχ hp F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [array_sq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (· ^ 2) (Tensor.inChart_apply b₀ hχ hp F Fin.elim0 ![i,j,l])

variable (hg : IsRiemannian I g) (hc : Comparison g χ 2)
include hc

theorem components_le {m : ℕ} (hp : p ∈ χ.source) (F : Tensor.Field X M 0 m) :
    ‖components hχ hp F‖ ≤ 2 ^ ((m:ℝ) / 2) * hg.tensorNorm (F p) := by
  have hh := (tensor_comparison hg hχ (by norm_num : (1:ℝ) ≤ 2) hc hp (F p)).1
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact (inv_mul_le_iff₀ (by positivity)).mp hh

theorem form_le (k : BilinearField I M) (hy : y ∈ χ.target) :
    ‖metricMatrix χ k y‖ ≤ 2 * hg.tensorNorm (Tensor.ofFormField k (χ.symm y)) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  rw [form_norm hχ hp,χ.left_inv hp]
  simpa using components_le hχ hg hc hp (Tensor.ofFormField k)

theorem entries_le (F : Tensor.Field X M 0 3) (hy : y ∈ χ.target) :
    ‖entries χ F y‖ ≤ 2 ^ (3/2:ℝ) * hg.tensorNorm (F (χ.symm y)) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  rw [derivative_norm hχ hp,χ.left_inv hp]
  simpa using components_le hχ hg hc hp F

include hg in
theorem inverse_le (hy : y ∈ χ.target) : ‖euclideanOperator (metricMatrix χ g y)⁻¹‖ ≤ 2 := by
  let G := metricMatrix χ g y
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr ((coordinate_metric hg hχ).pos y hy).det_pos.ne'
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 2)
  intro x
  let v := euclideanOperator G⁻¹ x
  have he : G.toEuclideanLin v = x := by
    change euclideanOperator G (euclideanOperator G⁻¹ x) = _
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hu,euclideanOperator_one]
  have hl : (2:ℝ)⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
    rw [show G = _ from rfl,metric_quadratic]
    exact (hc _ hy v).1
  rw [matrix_form_inner,he] at hl
  have hh := (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hl.trans (real_inner_le_norm v x))
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with h|h
  · rw [← h]; positivity
  exact le_of_mul_le_mul_left (by nlinarith only [hh]) h

end Curvature.Harmonic.Buffered
