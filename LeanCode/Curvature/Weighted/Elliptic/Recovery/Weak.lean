import Curvature.Weighted.Elliptic.Buffer
import Curvature.Calculus.MatrixBounds

/-!
# Scalar weak solutions as divergence equations

For `sc:weighted-elliptic:local-recovery`, multiply by the actual
coordinate density and apply the interior difference-quotient theorem.
The same Hessian is used on the entire open set and on every plateau.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Geometric

open RicciCoordinates (Mat density)
open Curvature.Elliptic.DifferenceQuotient (WeakDivergence applyField local_hessian)
variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}

def principal (g : X → Mat 3) (x : X) := density g x • (g x)⁻¹

def forcing (g : X → Mat 3) (Z f u : X → ℝ) (x : X) := density g x * (Z x * u x - f x)

theorem Metric.principal_smooth (hg : Metric U g) : ContDiffOn ℝ ∞ (principal g) U :=
  hg.density_smooth.smul
    (MatrixBounds.smooth_inverse hg.smooth (fun _ hx => (hg.positive _ hx).det_pos.ne'))

theorem Metric.principal_pos (hg : Metric U g) {x : X} (hx : x ∈ U) :
    (principal g x).PosDef :=
  (hg.positive x hx).inv.smul (hg.one.density_pos hx)

theorem Metric.principal_pair (hg : Metric U g) (u : X → ℝ) (φ : 𝓓(U,ℝ)) {x : X} (hx : x ∈ U) :
    ⟪applyField (principal g) (gradient U u) x,
      Curvature.Elliptic.DifferenceQuotient.gradient φ x⟫ =
      density g x * pair g x (gradient U u x) (differential φ x) := by
  rw [← hg.row_pair u φ hx,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact Finset.sum_congr rfl fun i _ => by rw [Sobolev.testD_cons,Sobolev.testD_nil]; rfl

namespace WeakSolution

variable (h : WeakSolution U g Z f u)
include h

theorem divergence :
    WeakDivergence U (applyField (principal g) (gradient U u)) (forcing g Z f u) := by
  intro φ
  have he := h.split φ
  have hp := (h.metric.integrable_iff _).mp (h.metric.potential_integrable h.potential h.regular φ)
  have hf := (h.metric.integrable_iff _).mp (h.metric.source_integrable h.source φ)
  rw [h.metric.integral,h.metric.integral,h.metric.integral] at he
  rw [setIntegral_congr_fun U.isOpen.measurableSet (fun _ hx => h.metric.principal_pair u φ hx)]
  have he' : (fun x => forcing g Z f u x * φ x) =
      fun x => density g x * (Z x * u x * φ x) - density g x * (f x * φ x) := by
    funext x
    unfold forcing
    ring
  rw [he',integral_sub hp hf]
  exact by linarith only [he]

theorem forcing_local (hz : ContDiffOn ℝ ∞ Z U) : LocalL2 U (forcing g Z f u) := by
  have hu : LocalL2 U (fun x => Z x * u x) :=
    h.regular.localL2.smul_continuous hz.continuousOn
  have hh : LocalL2 U (fun x => Z x * u x - f x) :=
    fun L hs hc => (hu _ hs hc).sub (h.source _ hs hc)
  exact hh.smul_continuous h.metric.density_smooth.continuousOn

theorem local_two (hz : ContDiffOn ℝ ∞ Z U) : LocalSobolev U 2 u := by
  have hu := h.regular
  obtain ⟨H,hH⟩ := local_hessian h.metric.principal_smooth
    (fun _ hx => h.metric.principal_pos hx) hu.localL2 hu.weak_gradient hu.gradient_local
    (h.forcing_local hz) h.divergence
  have hh : LocalL2 U H := hH.1
  exact local_of_hessian hu.localL2 hu.gradient_local hh hu.weak_gradient
    ((Curvature.Elliptic.weak_hessian_eq hu.weak_gradient hu.gradient_local.locallyIntegrable
      hh.locallyIntegrable).mp hH.2)

end WeakSolution
end Curvature.Weighted.Geometric
