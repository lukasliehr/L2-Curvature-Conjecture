import Curvature.Harmonic.Approximation
import Curvature.Analysis.MatrixEstimates

/-!
# Jacobians and errors in Euclidean metric changes

`st:fd019-3:continuous-bound` and `st:fd019-3:metric-change`. The two
undifferentiated Jacobian bounds use the operator norm. All derivatives
use the Euclidean norms on the full ordered arrays, with the Frobenius
norm on the matrix entries.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic

theorem continuous_bound {E : Type*} [NormedAddCommGroup E] {U : Set X} {f : X → E}
    {m : ℝ} {x : X} (ho : IsOpen U) (hf : ContinuousOn f U) (hm : 0 ≤ m)
    (hb : eLpNorm f ⊤ (volume.restrict U) ≤ ENNReal.ofReal m) (hx : x ∈ U) :
    ‖f x‖ ≤ m := by
  rw [eLpNorm_exponent_top] at hb
  have he : (fun y => max ‖f y‖ m) =ᵐ[volume.restrict U] fun _ => m := by
    filter_upwards [enorm_ae_le_eLpNormEssSup f (volume.restrict U)] with y hy
    apply max_eq_right
    rw [← ENNReal.ofReal_le_ofReal_iff hm, ofReal_norm]
    exact hy.trans hb
  exact max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq he ho (hf.norm.sup continuousOn_const) continuousOn_const hx)

namespace MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {U : Set X} {Y : X → X} {g : X → Mat 3} {K : ℝ}

/-- The columns are the derivatives in the three ordered coordinate directions. -/
def matrixOf : (X →L[ℝ] X) →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := Matrix.of fun i j => A (Sobolev.axis j) i
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }

def jac (Y : X → X) (x : X) : Mat 3 := matrixOf (fderiv ℝ Y x)

theorem jac_apply (Y : X → X) (x : X) (i j : Fin 3) :
    jac Y x i j = fderiv ℝ Y x (Sobolev.axis j) i := rfl

theorem operator_matrixOf (A : X →L[ℝ] X) : euclideanOperator (matrixOf A) = A := by
  have he (j : Fin 3) : euclideanOperator (matrixOf A) (Sobolev.axis j) = A (Sobolev.axis j) := by
    rw [euclideanOperator_apply]
    change WithLp.toLp 2 (matrixOf A *ᵥ Pi.single j 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  ext1 z
  conv_lhs => rw [← Sobolev.sum_coord_axis z]
  simp only [map_sum, map_smul, he]
  simp only [← map_smul, ← map_sum, Sobolev.sum_coord_axis]

theorem operator_jac (Y : X → X) (x : X) : euclideanOperator (jac Y x) = fderiv ℝ Y x :=
  operator_matrixOf _

theorem smooth_jac (ho : IsOpen U) (hy : ContDiffOn ℝ ∞ Y U) : ContDiffOn ℝ ∞ (jac Y) U :=
  matrixOf.contDiff.comp_contDiffOn (hy.fderiv_of_isOpen ho (by simp))

def transpose : Mat 3 →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap

theorem euclideanMetric_eq (Y : X → X) (x : X) :
    Approximation.euclideanMetric Y x = (jac Y x)ᵀ * jac Y x := by
  ext i j
  simp only [Approximation.euclideanMetric, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, jac_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

def error (g : X → Mat 3) (Y : X → X) := g - Approximation.euclideanMetric Y

def changed (g : X → Mat 3) (Z : X → X) (y : X) := (jac Z y)ᵀ * g (Z y) * jac Z y

theorem smooth_error (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hy : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (error g Y) U := by
  have hj := smooth_jac ho hy
  unfold error
  apply hg.sub
  simp_rw [show Approximation.euclideanMetric Y = fun x => (jac Y x)ᵀ * jac Y x from
    funext (euclideanMetric_eq Y)]
  exact (transpose.contDiff.comp_contDiffOn hj).mul hj

def errorSize (U : Set X) (E : X → Mat 3) (Y : X → X) : ℝ≥0∞ :=
  let μ := volume.restrict U
  eLpNorm E ⊤ μ + eLpNorm (fun x => (1 + ‖D₁ (jac Y) x‖) * ‖D₁ E x‖) 2 μ +
    eLpNorm (D₂ E) 2 μ

def envelope (Y : X → X) (E : X → Mat 3) (m : ℝ) (x : X) : ℝ :=
  (1 + ‖D₁ (jac Y) x‖) * ‖D₁ E x‖ + ‖D₂ E x‖ +
    m * (‖D₁ (jac Y) x‖ + ‖D₁ (jac Y) x‖^2 + ‖D₂ (jac Y) x‖)

def targetSize (V : Set X) (H : X → Mat 3) : ℝ≥0∞ :=
  let μ := volume.restrict V
  eLpNorm H ⊤ μ + (eLpNorm H 2 μ + eLpNorm (D₁ H) 2 μ + eLpNorm (D₂ H) 2 μ)

/-- Separate bounds follow from the single sum hypothesis of the lemma. -/
structure Data (U : Set X) (Y : X → X) (g : X → Mat 3) (K : ℝ) : Prop where
  openSet : IsOpen U
  smooth : ContDiffOn ℝ ∞ Y U
  metric : ContDiffOn ℝ ∞ g U
  invertible : ∀ x ∈ U, (fderiv ℝ Y x).IsInvertible
  forward : ∀ x ∈ U, ‖fderiv ℝ Y x‖ ≤ K
  inverse : ∀ x ∈ U, ‖(fderiv ℝ Y x).inverse‖ ≤ K
  first : eLpNorm (D₁ (jac Y)) 4 (volume.restrict U) ≤ ENNReal.ofReal K
  second : eLpNorm (D₂ (jac Y)) 2 (volume.restrict U) ≤ ENNReal.ofReal K

theorem Data.of_sum (ho : IsOpen U) (hy : ContDiffOn ℝ ∞ Y U) (hg : ContDiffOn ℝ ∞ g U)
    (hi : ∀ x ∈ U, (fderiv ℝ Y x).IsInvertible) (hK : 1 ≤ K)
    (hb : (⨆ x ∈ U, ‖fderiv ℝ Y x‖ₑ) + (⨆ x ∈ U, ‖(fderiv ℝ Y x).inverse‖ₑ) +
        eLpNorm (D₁ (jac Y)) 4 (volume.restrict U) + eLpNorm (D₂ (jac Y)) 2 (volume.restrict U)
        ≤ ENNReal.ofReal K) : Data U Y g K := by
  refine ⟨ho, hy, hg, hi, ?_, ?_, (le_add_right (le_add_left le_rfl)).trans hb,
    (le_add_left le_rfl).trans hb⟩
  · intro x hx
    rw [← ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hK), ofReal_norm]
    exact (le_add_right (le_add_right (le_add_right (le_iSup₂_of_le x hx le_rfl)))).trans hb
  · intro x hx
    rw [← ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hK), ofReal_norm]
    exact (le_add_right (le_add_right (le_add_left (le_iSup₂_of_le x hx le_rfl)))).trans hb

end MetricChange
end Curvature.Harmonic
