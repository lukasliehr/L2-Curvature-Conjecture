import Curvature.Initial.LocalLevels
import Curvature.Geometry.RiemannianGauss
import Curvature.Tensor.WeightedContractions.Trace

/-!
# Regular level geometry and its differential operators

All metric traces are on the indicated space. In particular the leaf
divergence of the second form contracts its derivative and first form
slot, leaving the second form slot free.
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

def normalAction (g : BilinearField I M) (u f : M → ℝ) : M → ℝ :=
  Curvature.act (normal g u) f

def q (g : BilinearField I M) (u : M → ℝ) := normalAction g u (lapse g u)

def dP (g : BilinearField I M) (u f : M → ℝ) : TangentField V M :=
  fun p => proj g u p (gradient I g f p)

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

include D in
theorem smooth_q : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (q g u) U :=
  Optical.smooth_action D.metric.toSmoothMetric D.open_set D.smooth_normal D.smooth_lapse

include D in
theorem smooth_dP {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) : SmoothOn (dP g u f) U :=
  D.smooth_proj D.open_set Subset.rfl (Optical.smooth_gradient D.metric.toSmoothMetric D.open_set hf)

def thetaSq (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  (g p).toBilinForm.comp (D.shape p) (D.shape p)

theorem thetaSq_apply (p : M) (v w : TangentSpace I p) :
    D.thetaSq p v w = g p (D.shape p v) (D.shape p w) := rfl

def normSq (p : M) : ℝ :=
  LinearMap.trace ℝ _ ((D.metric.flat p).symm.toLinearMap.comp (D.thetaSq p))

def hessian (f : M → ℝ) : Tensor.Field V M 0 2 :=
  Tensor.hessian (finBasis ℝ V) D.metric.toSmoothMetric f

def laplace (f : M → ℝ) (p : M) : ℝ :=
  Tensor.scalarEquiv _ (tracePair (D.metric.flat p) (D.hessian f p))

variable (s : ℝ)

def leafHessian (f : M → ℝ) :
    letI := (D.embedded s).charted
    Tensor.Field Plane (level U u s) 0 2 :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Tensor.hessian (finBasis ℝ Plane) (D.riemannian s).toSmoothMetric (f ∘ Subtype.val)

def leafLaplace (f : M → ℝ) (x : level U u s) : ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Tensor.scalarEquiv _ (tracePair ((D.riemannian s).flat x) (D.leafHessian s f x))

def derivativeTheta :
    letI := (D.embedded s).charted
    Tensor.Field Plane (level U u s) 0 3 :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  Tensor.covariantDerivative (finBasis ℝ Plane) (D.riemannian s).toSmoothMetric
    (Tensor.ofFormField (D.restrict s D.theta))

def divTheta :
    letI := (D.embedded s).charted
    Tensor.Field Plane (level U u s) 0 1 :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  fun x => tracePair ((D.riemannian s).flat x) (D.derivativeTheta s x)

/-- Half the scalar curvature avoids choosing a preferred frame. -/
def gaussCurvature (x : level U u s) : ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  (D.riemannian s).toSmoothMetric.scalar x / 2

theorem gaussCurvature_eq (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      D.gaussCurvature s x =
        D.gamma s x ((D.riemannian s).toSmoothMetric.mixed x (e 0) (e 1) (e 1)) (e 0) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro e he
  rw [gaussCurvature, (D.riemannian s).scalar_two e he, SmoothMetric.lower_mixed]
  ring

end Data
end Curvature.Initial.LocalLevels
