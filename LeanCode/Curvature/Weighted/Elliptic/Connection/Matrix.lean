import Curvature.Weighted.Elliptic.Connection.Contractions
import Curvature.LinearAlgebra.EllipticBounds
import Curvature.Calculus.MatrixBounds

/-!
# Pointwise coordinate bounds with the full ellipticity parameter

In Lemma 16.21 (`st:fe016-1:connection`), each lower Christoffel
slot is raised by the inverse matrix acting on one column. The
Frobenius sum over both remaining indices preserves the operator
constant. The three permutations contribute exactly the factor 3/2.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic.Buffered (symbols array array_sq flip₁ cycle)
open Harmonic (metricMatrix)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Γ Mat)

private def column (v : X) : Mat 3 := Matrix.of fun i j => if j = 0 then v i else 0

private theorem column_norm (v : X) : ‖column v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq,EuclideanSpace.real_norm_sq_eq]
  simp [column,ite_pow]

private theorem column_mul (A : Mat 3) (v : X) :
    column (euclideanOperator A v) = A * column v := by
  ext i j
  by_cases hj : j = 0
  · subst j
    simp [column,Matrix.mul_apply,euclideanOperator_apply,Matrix.mulVec,dotProduct]
  · simp [column,Matrix.mul_apply,hj]

theorem raise_symbols (H : Harmonic.Buffered.Array) (B : Mat 3) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hi : ‖euclideanOperator B‖ ≤ Λ) :
    ‖array (fun i j k => (1/2:ℝ) * ∑ l, B k l * H i j l)‖ ≤ Λ/2 * ‖H‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,array_sq,array_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let v : X := WithLp.toLp 2 (H i j)
  have he : ‖(1/2:ℝ) • euclideanOperator B v‖ ≤ Λ/2 * ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [(euclideanOperator B).le_of_opNorm_le hi v]
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hs
  exact hs

theorem symbols_bound (G : X → Mat 3) (x : X) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hi : ‖euclideanOperator (G x)⁻¹‖ ≤ Λ) :
    ‖symbols G x‖ ≤ 3/2 * Λ * ‖D₁ G x‖ := by
  let A := D₁ G x
  let B := array fun i j k => A j i k
  let C := array fun i j k => A k i j
  refine (raise_symbols (A+B-C) (G x)⁻¹ hΛ hi).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le A B) le_rfl)) (by positivity : 0 ≤ Λ/2)).trans_eq ?_
  rw [show ‖B‖ = ‖A‖ from flip₁ A,show ‖C‖ = ‖A‖ from cycle A]
  change Λ/2 * (‖A‖ + ‖A‖ + ‖A‖) = 3/2 * Λ * ‖A‖
  ring

namespace AtlasData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (q : A.Index) {x : X}

theorem inv_mul (hx : x ∈ (A.chart q).target) (B : Mat 3) :
    ‖(metricMatrix (A.chart q) g x)⁻¹ * B‖ ≤ A.Λ * ‖B‖ := by
  have hp := (Harmonic.coordinate_metric hg (A.atlas q)).pos x hx
  refine ((elliptic_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
    A.one ?_).2.2 B).2.1
  intro v
  rw [Harmonic.metric_quadratic]
  exact (A.comparison q).bound x ((A.chart q).image_source_eq_target.symm.subset hx) v

theorem inv_operator (hx : x ∈ (A.chart q).target) :
    ‖euclideanOperator (metricMatrix (A.chart q) g x)⁻¹‖ ≤ A.Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans A.one) fun v => ?_
  rw [← column_norm,column_mul,← column_norm v]
  exact A.inv_mul q hx _

theorem inverse_norm (hx : x ∈ (A.chart q).target) :
    ‖(metricMatrix (A.chart q) g x)⁻¹‖ ≤ √3 * A.Λ := by
  refine (MatrixBounds.frobenius_le _).trans ?_
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (A.inv_operator q hx) (Real.sqrt_nonneg _)

theorem inv_error (hx : x ∈ (A.chart q).target) :
    ‖1 - (metricMatrix (A.chart q) g x)⁻¹‖ ≤ A.Λ * ‖metricMatrix (A.chart q) g x - 1‖ := by
  have hp := (Harmonic.coordinate_metric hg (A.atlas q)).pos x hx
  have h := A.inv_mul q hx (metricMatrix (A.chart q) g x - 1)
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at h

theorem gamma_smooth (k i j : Fin 3) :
    ContDiffOn ℝ ∞ (Γ (metricMatrix (A.chart q) g) k i j) (A.chart q).target := by
  have he := ((hg.chart_metric (A.atlas q)).smooth_christoffel.clm_apply
    (contDiffOn_const (c := Sobolev.axis i))).clm_apply (contDiffOn_const (c := Sobolev.axis j))
  refine ((EuclideanSpace.proj k : X →L[ℝ] ℝ).contDiff.comp_contDiffOn he).congr fun x hx => ?_
  rw [RicciCoordinates.Γ_chart (Harmonic.metricMatrix_two hg (A.atlas q))
    (Harmonic.smooth_metricMatrix hg (A.atlas q)) hx,Harmonic.field_metricMatrix]
  rfl

theorem Dg_eq (x : X) : A.Dg q x = ‖D₁ (metricMatrix (A.chart q) g) x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),Sobolev.gradient_norm_sq]
  rfl

theorem symbols_le (hx : x ∈ (A.chart q).target) :
    ‖symbols (metricMatrix (A.chart q) g) x‖ ≤ (3/2 * A.Λ) * A.Dg q x := by
  rw [A.Dg_eq]
  exact symbols_bound _ _ (zero_le_one.trans A.one) (A.inv_operator q hx)

theorem core_symbols (j : Fin A.nc) (hx : x ∈ Metric.ball (0:X) 2) :
    ‖symbols (metricMatrix (A.cores j) g) x‖ₑ ≤ ENNReal.ofReal ((3/2)*A.Λ) * A.Gc := by
  have hp := zero_lt_one.trans_le A.one
  have ht : x ∈ (A.cores j).target := by
    rw [A.core_target]
    exact Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hx
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (A.symbols_le (.inr j) ht)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (le_iSup_of_le j (le_iSup_of_le x (le_iSup (fun _ : x ∈ Metric.ball (0:X) 2 => ENNReal.ofReal (A.Dg (.inr j) x)) hx))) _

end AtlasData
end Curvature.Weighted.Elliptic
