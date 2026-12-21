import Curvature.Initial.Structure.NormalSlots
import Curvature.Initial.Structure.Mean
import Curvature.Geometry.BorelNorm.Jets

/-!
# Ambient tensors for the normal lapse equation

The tensor divergence contracts the derivative and first tensor
slots. We retain both the tensor and evaluated forms of the covectors
that occur in subsequent derivatives.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


variable (k : BilinearField 𝓘(ℝ,V) M)

/-- Ambient divergence, with the differentiating direction first. -/
def divergenceTensor (A : Tensor.Field V M 0 2) : Tensor.Field V M 0 1 :=
  fun p => tracePair (D.metric.flat p)
    (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric A p)

def divKTensor : Tensor.Field V M 0 1 := D.divergenceTensor (Tensor.ofFormField k)

/-- The constraint one-form J. -/
def divK (p : M) : Dual ℝ (TangentSpace I p) :=
  Tensor.oneFormEquiv _ (D.divKTensor k p)

/-- The scalar constraint E. -/
def energy (p : M) : ℝ :=
  D.metric.toSmoothMetric.scalar p - D.metric.tensorNorm (Tensor.ofFormField k p) ^ 2

def normalKTensor : Tensor.Field V M 0 2 :=
  Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric (normal g u) (Tensor.ofFormField k)

def normalK (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  Optical.bilinear (D.normalKTensor k p)

/-- The combined source T, with both its covariant slots. -/
def sourceTensor : Tensor.Field V M 0 2 :=
  D.normalKTensor k + D.metric.ricciJetTensor 0

def combined (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  Optical.bilinear (D.sourceTensor k p)

theorem combined_apply (p : M) (v w : TangentSpace I p) :
    D.combined k p v w = D.normalK k p v w + D.metric.ricciValue p v w := by
  letI := tangent_finite I p
  rw [combined, normalK, Optical.bilinear_apply, Optical.bilinear_apply, Optical.value,
    Optical.value, sourceTensor, Pi.add_apply, map_add ]
  apply congrArg (_ + ·)
  rw [← Tensor.covariant_apply,
    SmoothMetric.ricciJetTensor, LinearEquiv.apply_symm_apply]
  rfl

/-- Subtract the differentiated constraint one-form and half the
differential of the scalar constraint. -/
def residual (p : M) : Dual ℝ (TangentSpace I p) :=
  Tensor.oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) p) -
    Tensor.oneFormEquiv _ (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric
      (normal g u) (D.divKTensor k) p) -
    (1 / 2 : ℝ) • (mvfderiv I (D.energy k) p).toLinearMap

def eta (s : ℝ) (Z : TangentField V M) (x : level U u s) :
    letI := (D.embedded s).charted
    Dual ℝ (TangentSpace J x) :=
  letI := (D.embedded s).charted
  ((D.combined k x.val).flip (Z x.val)).comp (D.incl s x).toLinearMap

theorem eta_apply (s : ℝ) (Z : TangentField V M) (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v, D.eta k s Z x v = D.combined k x.val (D.incl s x v) (Z x.val) := fun _ => rfl

/-- The leaf one-form H. The scalar mean curvature is named `mean`. -/
def H (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    Dual ℝ (TangentSpace J x) :=
  letI := (D.embedded s).charted
  (-D.eta k s (normal g u) x)

end Data
end Curvature.Initial.LocalLevels
