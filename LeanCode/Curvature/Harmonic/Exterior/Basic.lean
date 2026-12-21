import Curvature.Harmonic.ChartBounds.Coordinates
import Curvature.Harmonic.Volume
import Curvature.Weighted.Basic
import Curvature.Tensor.Derivative
import Curvature.Tensor.MetricField

/-!
# Elliptic harmonic coordinates near infinity

Definition 17.66. The chart range is the entire exterior of the given
closed Euclidean ball. Tensors need only be regular on the chart
source. Each derivative adds a new leading slot.

See `st:fd019-4:chart`.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix Matrix.Norms.Frobenius ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic

open Atlas
open RicciCoordinates (Mat Jet part)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r Λ : ℝ}

structure ExteriorChart (hg : IsRiemannian I g) (r Λ : ℝ) where
  y : OpenPartialHomeomorph M X
  radius : 0 < r
  one : 1 ≤ Λ
  chart : y ∈ maximalAtlas I ∞ M
  target : y.target = (Weighted.exterior r : Set X)
  harmonic : HarmonicCoordinates hg y
  elliptic : Comparison g y Λ

namespace ExteriorChart

variable (c : ExteriorChart hg r Λ) {x : X} {d : ℕ}

theorem mem_target : x ∈ c.y.target ↔ r < ‖x‖ := by rw [c.target]; rfl

def G := metricMatrix c.y g

def a (x : X) := (c.G x)⁻¹

def F := RicciCoordinates.grad c.G

def Q (x : X) := RicciCoordinates.Q (c.a x) (c.F x)

def Γ := RicciCoordinates.Γ c.G

abbrev basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def derivatives (hg : IsRiemannian I g) (U : Tensor.Field X M 0 d) :
    (j : ℕ) → Tensor.Field X M 0 (d+j)
  | 0 => U
  | j+1 => Tensor.covariantDerivative basis hg.toSmoothMetric (derivatives hg U j)

def V (U : Tensor.Field X M 0 d) (j : ℕ) (J : Fin (d+j) → Fin 3) : X → ℝ :=
  Tensor.inChart basis c.y (derivatives hg U j) Fin.elim0 J

def R := RicciCoordinates.ricci c.G

def J (k : BilinearField I M) := metricMatrix c.y k

theorem regular_derivatives {U : Tensor.Field X M 0 d}
    (hu : Tensor.RegularOn basis ∞ U c.y.source) (j : ℕ) :
    Tensor.RegularOn basis ∞ (derivatives hg U j) c.y.source := by
  induction j with
  | zero => exact hu
  | succ j ih => exact Tensor.smooth_covariantDerivative hg.toSmoothMetric c.y.open_source ih

theorem V_smooth {U : Tensor.Field X M 0 d} (hu : Tensor.RegularOn basis ∞ U c.y.source)
    (j : ℕ) (J : Fin (d+j) → Fin 3) : ContDiffOn ℝ ∞ (c.V U j J) c.y.target :=
  (c.regular_derivatives hu j c.y c.chart Fin.elim0 J).mono
    (fun _ hx => ⟨hx,c.y.map_target hx⟩)

theorem V_succ {U : Tensor.Field X M 0 d} (hu : Tensor.RegularOn basis ∞ U c.y.source)
    (j : ℕ) (J : Fin (d+j+1) → Fin 3) (hx : x ∈ c.y.target) :
    c.V U (j+1) J x = Tensor.covarAt basis g c.y (derivatives hg U j) x
      (basis (J 0)) Fin.elim0 (Fin.tail J) := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn hx
  exact Tensor.covariantDerivative_inChart hg.toSmoothMetric c.chart hp c.y.open_source hp
    (c.regular_derivatives hu j) Fin.elim0 J

theorem J_eq (k : BilinearField I M) (hx : x ∈ c.y.target) (i j : Fin 3) :
    c.J k x i j = c.V (Tensor.ofFormField k) 0 ![i,j] x := by
  rw [V,derivatives,Tensor.inChart_ofFormField basis c.chart k Fin.elim0 ![i,j] hx]
  simp [J,metricMatrix,basis,Sobolev.axis]

theorem R_eq (hx : x ∈ c.y.target) (i j : Fin 3) :
    c.R x i j = c.V (ricci hg) 0 ![i,j] x := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn hx
  rw [V,derivatives,Tensor.inChart_apply basis c.chart hp,Tensor.components_eq_evaluate,ricci_apply,
    ricci_inChart hg c.chart hp,R,G,metricMatrix_ricci hg c.chart (c.y.map_source hp)]
  simp only [Function.comp_apply,coordinateBasis_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp [basis,Sobolev.axis]

end ExteriorChart
end Curvature.Harmonic
