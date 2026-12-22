import Curvature.Initial.CapFactor.Basic

/-!
# The skew tangent field for the cap estimate

For `st:initial-dd:global-factor`, the tangent field is formed
at the fixed center. Its Euclidean divergence is zero, because
the Hessian of the phase is symmetric in the two Cartesian slots.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis classicalGradient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

theorem phase_smooth (P : Pair) (w : Sphere) : ContDiff ℝ ∞ (P.G.phase w).u :=
  (RowFields.regular P).spatial w

theorem q_smooth (P : Pair) (w : Sphere) : ContDiff ℝ ∞ (q P.G w) :=
  Cap.gradient_smooth (phase_smooth P w)

theorem tangent_smooth (P : Pair) (s : Side P.caps) (A : Mat 3) :
    ContDiff ℝ ∞ (tangent P s A) :=
  (euclideanOperator A).contDiff.comp (q_smooth P s.center)

theorem Dx_bound (P : Pair) (w : Sphere) (x : Space) :
    ‖fderiv ℝ (P.G.phase w).u x‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [Real.norm_eq_abs,(P.G.phase w).du (mem_univ x),abs_mul,
    abs_of_pos (inv_pos.mpr (P.G.a_pos w x))]
  have ha := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
    (P.g2.lapse_bounds w x).1)
  rw [one_div,one_div] at ha
  have hh : |P.G.metric.dot x (P.G.N w x) v| ≤ 2 * ‖v‖ := by
    refine (ForcedStrip.VectorTrace.Elliptic.form_le (P.G.positive x) _ _).trans ?_
    change P.G.metric.length x (P.G.N w x) * P.G.metric.length x v ≤ _
    rw [RowFields.unit,one_mul]
    exact RowFields.upper P x v
  exact (mul_le_mul ha hh (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem q_bound (P : Pair) (w : Sphere) (x : Space) : ‖q P.G w x‖ ≤ 4 := by
  have he : fderiv ℝ (P.G.phase w).u x = innerSL ℝ (q P.G w x) :=
    ContinuousLinearMap.ext (CapTests.differential _ _ _)
  rw [← innerSL_apply_norm (𝕜 := ℝ),← he]
  exact Dx_bound P w x

private theorem skew_sum {A : Mat 3} (ha : Aᵀ = -A)
    (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, A i j * f i j = 0 := by
  have he : (∑ i, ∑ j, A i j * f i j) = -(∑ i, ∑ j, A i j * f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      have hh : A j i = -A i j := congrArg (fun M : Mat 3 => M i j) ha
      rw [hh,hf j i,neg_mul]
  linarith only [he]

private theorem skew_pair {A : Mat 3} (ha : Aᵀ = -A) (v : Space) :
    ⟪v,euclideanOperator A v⟫ = 0 := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    euclideanOperator_apply]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    show v i * (A i j * v j) = A i j * (v i * v j) by ring).trans
      (skew_sum ha (fun i j => v i * v j) (fun _ _ => mul_comm ..))

private theorem symmetric (P : Pair) (w : Sphere) (x : Space) (i j : Fin 3) :
    fderiv ℝ (q P.G w) x (axis i) j = fderiv ℝ (q P.G w) x (axis j) i := by
  have hs := (phase_smooth P w).contDiffAt (x := x)
  have hd := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hc := ((q_smooth P w).differentiable (by simp) x).hasFDerivAt
  have he (a b : Fin 3) : fderiv ℝ (q P.G w) x (axis a) b =
      fderiv ℝ (fderiv ℝ (P.G.phase w).u) x (axis a) (axis b) :=
    (DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp x hc).fderiv.symm)
      (axis a)).trans (DFunLike.congr_fun (Chart.hasFDerivAt_eval hd (axis b)).fderiv (axis a))
  rw [he,he]
  exact (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp) _ _

namespace Data
variable (h : Data P s t b D E K Cco cT A)
include h

theorem tangent_bound (x : Space) : ‖tangent P s A x‖ ≤ 4 :=
  ((euclideanOperator A).le_of_opNorm_le h.matrix.norm _).trans
    ((one_mul _).trans_le (q_bound P s.center x))

theorem tangent_length (x : Space) : P.G.metric.length x (tangent P s A x) ≤ 8 :=
  (RowFields.upper P x _).trans (by linarith only [h.tangent_bound x])

theorem coefficient_bound (x : Space) (j : Fin 3) : |coefficient P s A x j| ≤ 16 :=
  (ForcedStrip.VectorTrace.Elliptic.form_le (P.G.positive x) _ _).trans
    ((mul_le_mul (h.tangent_length x) (RowFields.axis_le P x j)
      (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem annihilates (x : Space) :
    fderiv ℝ (P.G.phase s.center).u x (tangent P s A x) = 0 :=
  (CapTests.differential ..).trans (skew_pair h.matrix.skew _)

theorem divergence (x : Space) : ∑ i, fderiv ℝ (tangent P s A) x (axis i) i = 0 := by
  have he := (euclideanOperator A).hasFDerivAt.comp x
    ((q_smooth P s.center).differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (tangent P s A) _ x at he
  rw [he.fderiv]
  exact skew_sum h.matrix.skew _ (symmetric P s.center x)

end Data
end Curvature.Initial.CapFactor
