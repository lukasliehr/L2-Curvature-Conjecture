import Curvature.Coulomb.Canonical.Columns
import Curvature.Coulomb.Initial.ChartGeometry
import Curvature.Coulomb.Window.Cartesian
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The Ricci tensor of a metric close to the identity

For `st:coulomb:canonical-lemma`. The metric length of a covariant tensor is at most the length of
its coordinate array times one factor for each slot. The coordinate formula bounds the components of
the Ricci tensor by `C (|D²g| + |Dg|²)`.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open Atlas (coordinateBasis coordinateBasis_apply)
open Connection.Temporal (entriesL)
open CoordinateDensity (matrix form metric_on)
open Harmonic (X metricMatrix Comparison tensor_comparison_sq metricMatrix_ricci ricci_inChart)
open MetricWeights (Comparable)
open Sobolev (axis classicalGradient)

local notation "I" => 𝓘(ℝ, X)

section Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {Λ : ℝ}

/-- The metric length of the Ricci tensor and the length of its coordinate matrix. -/
theorem ricci_length_sq (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) (hp : p ∈ χ.source) :
    hg.tensorNorm (Harmonic.ricci hg p) ^ 2 ≤
      Λ ^ 2 * ‖RicciCoordinates.ricci (metricMatrix χ g) (χ p)‖ ^ 2 := by
  let b := coordinateBasis hχ hp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 2) :=
    WithLp.toLp 2 (Tensor.components b 0 2 (Harmonic.ricci hg p))
  have hh : ‖A‖ ^ 2 = ‖RicciCoordinates.ricci (metricMatrix χ g) (χ p)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
      ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type, frobenius_norm_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change Tensor.components b 0 2 (Harmonic.ricci hg p)
      (Fin.elim0, (finTwoArrowEquiv _).symm (i,j)) ^ 2 = _
    rw [Tensor.components_eq_evaluate, Harmonic.ricci_apply, ricci_inChart hg hχ hp,
      metricMatrix_ricci hg hχ (χ.map_source hp)]
    simp only [Function.comp_apply, b, coordinateBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    have he := (finTwoArrowEquiv (Fin 3)).apply_symm_apply (i,j)
    change ((finTwoArrowEquiv (Fin 3)).symm (i,j) 0,
      (finTwoArrowEquiv (Fin 3)).symm (i,j) 1) = _ at he
    rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
    simp [Sobolev.axis]
  have h := (tensor_comparison_sq hg hχ hΛ hc hp (Harmonic.ricci hg p)).2
  change _ ≤ Λ ^ 2 * ‖A‖ ^ 2 at h
  rwa [hh] at h

end Charts

variable {g : BilinearField I X} (hg : IsRiemannian I g) (h : ∀ x, matrix g x ∈ band)
include hg h

/-- The sizes of the first two derivatives of the metric at a point. -/
theorem metric_sizes (x : X) : Initial.Sizes (form g) x ‖classicalGradient (matrix g) x‖
    ‖classicalGradient (classicalGradient (matrix g)) x‖ where
  lower v := by
    have hb := (band_form (h x) v).1
    rwa [show v.ofLp ⬝ᵥ matrix g x *ᵥ v.ofLp = g x v v from CoordinateDensity.quadratic g x v] at hb
  first u v w := Initial.gradient_form
    ((contDiffOn_univ.mp (metric_on hg).smooth).differentiable (by simp) x) u v w
  second u v w z :=
    Initial.gradient_form_second (contDiffOn_univ.mp (metric_on hg).smooth) x u v w z
  first_nonneg := norm_nonneg _
  second_nonneg := norm_nonneg _

/-- The pointwise bound of the Ricci tensor. -/
theorem ricci_pointwise (x : X) : hg.tensorNorm (Harmonic.ricci hg x) ≤
    1080 * (‖classicalGradient (classicalGradient (matrix g)) x‖ +
      ‖classicalGradient (matrix g) x‖ ^ 2) := by
  let a := ‖classicalGradient (matrix g) x‖
  let b := ‖classicalGradient (classicalGradient (matrix g)) x‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : Comparison g (OpenPartialHomeomorph.refl X) 4 := fun y _ v => by
    rw [Temporal.Interior.coefficients_refl]
    exact comparable_of_band h y v
  have h₁ := ricci_length_sq hg refl_chart (by norm_num : (1:ℝ) ≤ 4) hc (mem_univ x)
  have h₂ : ‖RicciCoordinates.ricci (metricMatrix (OpenPartialHomeomorph.refl X) g) x‖ ≤
      3 * (90 * (b + a ^ 2)) := by
    refine Initial.matrix_norm_le (by positivity) fun i j => ?_
    rw [metricMatrix_ricci hg refl_chart (mem_univ x), Temporal.Interior.coefficients_refl]
    have h₃ := Initial.ricci_le (metric_on hg) (mem_univ x) (metric_sizes hg h x)
      (fun v hv => hg.positive x v hv) (axis i) (axis j)
    rw [Sobolev.norm_axis, Sobolev.norm_axis, mul_one, mul_one] at h₃
    exact h₃.trans (by change 18 * b + 90 * a ^ 2 ≤ _; nlinarith)
  have h₃ : hg.tensorNorm (Harmonic.ricci hg x) ^ 2 ≤ (4 * (3 * (90 * (b + a ^ 2)))) ^ 2 := by
    refine h₁.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by norm_num)
  exact (le_abs_self _).trans ((abs_le_of_sq_le_sq h₃ (by positivity)).trans_eq (by ring))

end Curvature.Coulomb.Canonical
