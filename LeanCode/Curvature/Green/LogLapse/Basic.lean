import Curvature.Introduction.Size
import Curvature.Geometry.Bochner
import Curvature.DivCurl.Differential

/-!
# Scalar quantities for the local lapse estimate

For `st:global-maximal:lapse-W2`, all tensors are measured in the
Riemannian metric. Use a single regularization of the logarithmic
gradient and the actual covariant derivative of the second form.
-/

open Filter MeasureTheory Set Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X laplacian)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

structure Cutoff (U V : Opens M) (C : ℝ) (b : M → ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ) ∞ b
  compact : HasCompactSupport b
  support : tsupport b ⊆ V
  bounds : ∀ x, b x ∈ Icc (0:ℝ) 1
  one : ∀ x ∈ U, b x = 1
  deriv : ∀ x, hg.differentialNorm b x ≤ C
  laplace : ∀ x, |laplacian hg b x| ≤ C

def K (k : Tensor.Field X M 0 2) (x : M) := hg.tensorNorm (k x)
def V (k : Tensor.Field X M 0 2) (x : M) := K hg k x ^ 2
def dK (k : Tensor.Field X M 0 2) (x : M) :=
  hg.tensorNorm (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric k x)
def R (x : M) := hg.tensorNorm (hg.ricciJetTensor 0 x)
def z (w : M → ℝ) := hg.differentialNorm w
def f (_hg : IsRiemannian I g) (w : M → ℝ) (x : M) :=
  g x (gradient I g w x) (gradient I g w x)
def P (w : M → ℝ) (x : M) := hg.tensorNorm (Tensor.hessian Initial.basis hg.toSmoothMetric w x)
def u (w : M → ℝ) (x : M) := Real.sqrt (1 + f hg w x)

/-- Consequences of the logarithmic equation and the two Bochner
estimates, before testing against cutoffs. -/
structure Pointwise (k : Tensor.Field X M 0 2) (w : M → ℝ) : Prop where
  smooth_w : ContMDiff I 𝓘(ℝ) ∞ w
  smooth_f : ContMDiff I 𝓘(ℝ) ∞ (f hg w)
  smooth_V : ContMDiff I 𝓘(ℝ) ∞ (V hg k)
  smooth_u : ContMDiff I 𝓘(ℝ) ∞ (u hg w)
  sq : ∀ x, f hg w x = z hg w x ^ 2
  df : ∀ x, hg.differentialNorm (f hg w) x ≤ 2 * z hg w x * P hg w x
  dV : ∀ x, hg.differentialNorm (V hg k) x ≤ 2 * K hg k x * dK hg k x
  du : ∀ x, hg.differentialNorm (u hg w) x ≤ P hg w x
  lower : ∀ x, (P hg w x ^ 2 + f hg w x ^ 2) / 36 ≤
    (1/2:ℝ) * laplacian hg (f hg w) x + R hg x * f hg w x +
    2 * z hg w x * K hg k x * dK hg k x + 4 * V hg k x ^ 2
  upper : ∀ x, -laplacian hg (u hg w) x ≤
    2 * z hg w x * P hg w x + 2 * K hg k x * dK hg k x + R hg x * z hg w x

end Curvature.Green.LogLapse
