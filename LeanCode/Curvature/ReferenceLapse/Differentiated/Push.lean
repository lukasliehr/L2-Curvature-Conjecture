import Curvature.Elliptic.Flat.Inverse
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Harmonic.Laplacian
import Curvature.Measure.Divergence

/-!
# Tangent fields in a global chart

For `st:reference-lapse:differentiated:estimates`. The coordinate expression of a tangent field in a
global chart `y` acts on functions as the field does. With the density `ρ` of the metric, the flat
pairing of `ρA` with the gradient of a test is the pairing on the leaf with its volume. For the
gradient of `w` this field is `ρg⁻¹Dw = (I+E)Dw`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology RealInnerProductSpace
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic (CZ.D)
open Elliptic.Flat (pair grad)
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable weight)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {g : BilinearField I M}
    (y : Diffeomorph I I M X ∞) (A : ∀ p : M, TangentSpace I p) {w : M → ℝ} {ψ : X → ℝ}

/-- The coordinate expression of a tangent field in the chart y. -/
def push (x : X) : X := (mfderiv I I y (y.symm x) (A (y.symm x)) : X)

theorem push_apply (p : M) : push y A (y p) = (mfderiv I I y p (A p) : X) :=
  congrArg (fun q => (mfderiv I I y q (A q) : X)) (y.symm_apply_apply p)

/-- The value of a differential on a vector is the sum over the coordinates. -/
theorem sum_coordinates (v x : X) : ∑ a, v a * CZ.D a ψ x = fderiv ℝ ψ x v := by
  have h : v = ∑ a, v a • (axis a : X) := by
    ext i
    simp [axis,Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [h,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_eq_mul]
  rfl

theorem form_matrix (G : BilinearField I X) (x u v : X) :
    u.ofLp ⬝ᵥ MetricWeights.matrix G x *ᵥ v.ofLp = G x u v := by
  have he (v : X) : (b₃).toBasis.equivFun.symm v.ofLp = v := by
    apply (b₃).toBasis.equivFun.symm_apply_eq.mpr
    ext i
    simp
  rw [MetricWeights.matrix,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec,he,he]
  rfl

theorem push_action (hψ : ContDiff ℝ ∞ ψ) (p : M) :
    mvfderiv I (ψ ∘ y) p (A p) = fderiv ℝ ψ (y p) (push y A (y p)) := by
  have h := mfderiv_comp p (hψ.contMDiff.mdifferentiable (by simp) (y p))
    (y.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at h
  rw [push_apply]
  exact DFunLike.congr_fun h (A p)

variable [IsManifold I ∞ M]

theorem push_continuous (hA : ContMDiff I (I).tangent 1 (T% A)) : Continuous (push y A) := by
  have hc : Continuous fun x => (WithLp.ofLp (push y A x) : Fin 3 → ℝ) := by
    refine continuous_pi fun a => ?_
    have hp : ContDiff ℝ ∞ fun x : X => x a := (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff
    have h := (vector_action_continuous hA ((hp.contMDiff.comp y.contMDiff).of_le
      (by simp))).comp y.symm.continuous
    refine h.congr fun x => ?_
    obtain ⟨p,rfl⟩ := y.surjective x
    change mvfderiv I ((fun x : X => x a) ∘ y) (y.symm (y p)) (A (y.symm (y p))) = _
    rw [y.symm_apply_apply,push_action y A hp,
      show fderiv ℝ (fun x : X => x a) (y p) = EuclideanSpace.proj (𝕜 := ℝ) a from
        (EuclideanSpace.proj (𝕜 := ℝ) a).fderiv]
    rfl
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hc

variable (hg : IsRiemannian I g)

omit [IsManifold I ∞ M] in
theorem push_metric (p : M) (v : TangentSpace I p) :
    GlobalChart.metric g y (y p) (push y A (y p)) (mfderiv I I y p v : X) = g p (A p) v := by
  have h : inducedField I I y (GlobalChart.metric g y) = g := IsometricPullback.symm y.symm rfl
  have h₁ := congrArg (fun G : BilinearField I M => G p (A p) v) h
  rw [push_apply]
  exact h₁

omit [IsManifold I ∞ M] in
theorem push_norm {q : ℝ} (hq : 0 < q) (h : Comparable (GlobalChart.metric g y) q) (p : M) :
    ‖push y A (y p)‖ ≤ √q * √(g p (A p) (A p)) := by
  have h₁ := (h (y p) (push y A (y p))).1
  have h₂ := push_metric (g := g) y A p (A p)
  rw [← push_apply y A p] at h₂
  rw [h₂,inv_mul_le_iff₀ hq] at h₁
  rw [← Real.sqrt_mul hq.le]
  exact Real.le_sqrt_of_sq_le h₁

include hg in
/-- The gradient in the chart is `g⁻¹Dw`, with the flux matrix after the density. -/
theorem push_gradient (hw : ContMDiff I ℝ₀ ∞ w)
    (hp : ∀ x, (MetricWeights.matrix (GlobalChart.metric g y) x).PosDef) (x : X) :
    weight (GlobalChart.metric g y) x • push y (gradient I g w) x =
      grad (w ∘ y.symm) x + euclideanOperator
        (√(MetricWeights.matrix (GlobalChart.metric g y) x).det •
          (MetricWeights.matrix (GlobalChart.metric g y) x)⁻¹ - 1) (grad (w ∘ y.symm) x) := by
  obtain ⟨p,hx⟩ : ∃ p : M, y p = x := ⟨y.symm x,y.apply_symm_apply x⟩
  set G := GlobalChart.metric g y
  set m := MetricWeights.matrix G x
  set V := push y (gradient I g w) x with hV
  have hW : ContDiff ℝ ∞ (w ∘ y.symm) := contMDiff_iff_contDiff.mp (hw.comp y.symm.contMDiff)
  have h₁ (v : X) : G x V v = fderiv ℝ (w ∘ y.symm) x v := by
    rw [hV,← hx]
    obtain ⟨u,rfl⟩ := (y.mfderivToContinuousLinearEquiv (by simp) p).surjective v
    refine (push_metric y (gradient I g w) p u).trans ?_
    rw [hg.toSmoothMetric.gradient_pairing]
    have h₂ := push_action y (fun q => (u : X)) hW p
    rw [push_apply] at h₂
    have h₃ : (w ∘ y.symm) ∘ y = w := funext fun q => congrArg w (y.symm_apply_apply q)
    rw [h₃] at h₂
    exact h₂
  have h₂ : m *ᵥ V.ofLp = (grad (w ∘ y.symm) x).ofLp := by
    funext a
    have h₂ := form_matrix G x (axis a) V
    rw [show (axis a : X).ofLp = Pi.single a 1 from rfl,single_one_dotProduct] at h₂
    exact h₂.trans (((GlobalChart.riemannian y hg).symm _ _ _).trans (h₁ _))
  have h₃ : V.ofLp = m⁻¹ *ᵥ (grad (w ∘ y.symm) x).ofLp := by
    rw [← h₂,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hp x).det_pos.ne'),Matrix.one_mulVec]
  have h₄ : euclideanOperator (√m.det • m⁻¹ - 1) (grad (w ∘ y.symm) x) =
      weight G x • V - grad (w ∘ y.symm) x := by
    rw [euclideanOperator_apply,Matrix.sub_mulVec,Matrix.smul_mulVec,← h₃,Matrix.one_mulVec]
    rfl
  rw [h₄,add_sub_cancel]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The pairing of the coordinate field with its density is the pairing on the leaf. -/
theorem pair_chart (hψ : ContDiff ℝ ∞ ψ) :
    pair (fun x => weight (GlobalChart.metric g y) x • push y A x) ψ =
      ∫ p, mvfderiv I (ψ ∘ y) p (A p) ∂volumeMeasure hg := by
  have hG := GlobalChart.riemannian y hg
  have hm := (GlobalChart.measurePreserving y hg).integral_comp y.toHomeomorph.measurableEmbedding
    fun x => fderiv ℝ ψ x (push y A x)
  refine Eq.trans ?_ (hm.symm.trans
    (integral_congr_ae (.of_forall fun p => (push_action y A hψ p).symm)))
  rw [integral_withDensity_eq_integral_toReal_smul
    (MetricWeights.weight_continuous hG).measurable.ennreal_ofReal
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ∑ a, (weight (GlobalChart.metric g y) x • push y A x) a * CZ.D a ψ x = _
  have hr : (ENNReal.ofReal (weight (GlobalChart.metric g y) x)).toReal =
      weight (GlobalChart.metric g y) x := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  rw [sum_coordinates,map_smul]
  exact (congrArg (· • _) hr).symm

end Curvature.ReferenceLapse
