import Curvature.ClassicalLapse.KineticBound.Momentum.Divergence
import Curvature.Calculus.CompactDivergence

/-!
# Compact integration of the momentum constraint

Step 2 of `st:fd207-2:kinetic-bound`. Use the fourth power of
the cutoff as a test against the momentum current. Both
integrands are absolutely integrable before the cutoff is removed.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open Sequence.InitialHierarchy (combine combine_components combine_add regular_combine
  covAlong_combine covAlong_permute)
open Bochner (dfTensor)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g) {n η : M → ℝ} {p : M}

attribute [local instance] tangent

local notation "dn" => dfTensor b₀ hg.toSmoothMetric n
local notation "dK" => covariantDerivative b₀ hg.toSmoothMetric (ofFormField k)
local notation "Hₙ" => hessian b₀ hg.toSmoothMetric n

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem momentum_parts (hk : RegularOn b₀ ∞ (ofFormField k) univ)
    (hs : ∀ q v w, k q v w = k q w v) (hd : ∀ q, Initial.divergence hg k q = 0)
    (hn : ContMDiff I R ∞ n) (hη : ContMDiff I R ∞ η) (hc : HasCompactSupport η) :
    ∃ V : M → ℝ,
      (∀ x, |V x| ≤ hg.tensorNorm (ofFormField k x) * hg.differentialNorm η x *
        hg.differentialNorm n x) ∧
      Integrable (fun x => η x ^ 4 * metricPair (hg.flat x) 0 2 (ofFormField k x) (Hₙ x))
        (volumeMeasure hg) ∧
      Integrable (fun x => η x ^ 3 * V x) (volumeMeasure hg) ∧
      (∫ x, η x ^ 4 * metricPair (hg.flat x) 0 2 (ofFormField k x) (Hₙ x) ∂volumeMeasure hg) =
        -(4 * ∫ x, η x ^ 3 * V x ∂volumeMeasure hg) := by
  let Z := Momentum.vector hg k n
  let V := fun x => mvfderiv I η x (Z x)
  let φ := η*η*(η*η)
  have hz : ContMDiff I (I).tangent 1 (T% Z) :=
    (contMDiffOn_univ.mp (Momentum.smooth hg hk hn)).of_le (by simp)
  have hφ : ContMDiff I R 1 φ := ((hη.mul hη).mul (hη.mul hη)).of_le (by simp)
  have hK : IsCompact (tsupport φ ∩ vectorSupport Z) :=
    (hc.mul_right (f' := η)).mul_right.inter_right isClosed_closure
  have he (x) : φ x = η x ^ 4 := by simp only [φ,Pi.mul_apply]; ring
  have hf : (fun x => mvfderiv I φ x (Z x)) = fun x => 4 * (η x ^ 3 * V x) := by
    funext x
    have hu := hη.mdifferentiable (by simp) x
    have hu' := (hη.mul hη).mdifferentiable (by simp) x
    unfold φ V
    rw [mvfderiv_mul hu' hu',mvfderiv_mul hu hu]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  obtain ⟨hl,hr,hi⟩ := hg.global_parts (EuclideanSpace.basisFun (Fin 3) ℝ) hz hφ hK
  rw [hf] at hr hi
  simp only [he,Z,Momentum.divergence hg hk hs hd hn] at hl hi
  refine ⟨V,fun x => ?_,hl,?_,?_⟩
  · exact (DivCurl.differential_bound hg η x (Z x)).trans
      ((mul_le_mul_of_nonneg_left (Momentum.length hg k hn x) (hg.differentialNorm_nonneg η x)).trans_eq
        (by ring))
  · simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (4:ℝ) ≠ 0),one_mul]
      using! hr.const_mul ((4:ℝ)⁻¹)
  · rw [integral_const_mul] at hi
    exact hi

end Curvature.ClassicalLapse.Kinetic
