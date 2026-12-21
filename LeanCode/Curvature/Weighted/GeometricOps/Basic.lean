import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Harmonic.Condition
import Curvature.Green.Weak.Basic

/-!
# Scalar differential operators on an open Euclidean chart

Definition `st:weighted-elliptic-a:geometric-ops`. The metric is a
smooth positive definite real matrix on the open set. The test
measure is restricted before weighting, and all weak derivatives
use the equivalence relation for that same open set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Geometric
open RicciCoordinates (Mat density Γ part Metric₁)

structure Metric (Ω : Region) (g : X → Mat 3) : Prop where
  smooth : ContDiffOn ℝ ∞ g Ω
  positive : ∀ x ∈ Ω, (g x).PosDef

def laplace (Ω : Region) (g : X → Mat 3) (u : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * (hessian Ω u x i j - ∑ k, Γ g k i j x * gradient Ω u x k)

def measure (Ω : Region) (g : X → Mat 3) : Measure X :=
  (vol Ω).withDensity fun x => ENNReal.ofReal (density g x)

def pair (g : X → Mat 3) (x p q : X) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * p i * q j

def differential (φ : X → ℝ) (x : X) : X := WithLp.toLp 2 fun i => part i φ x

def integrand (Ω : Region) (g : X → Mat 3) (V f u : X → ℝ) (φ : 𝓓(Ω,ℝ)) (x : X) : ℝ :=
  pair g x (gradient Ω u x) (differential φ x) + V x * u x * φ x - f x * φ x

structure WeakSolution (Ω : Region) (g : X → Mat 3) (V f u : X → ℝ) : Prop where
  metric : Metric Ω g
  potential : Green.LocalLp volume Ω (3/2) V
  source : LocalL2 Ω f
  regular : LocalSobolev Ω 1 u
  equation : ∀ φ : 𝓓(Ω,ℝ), (∫ x, integrand Ω g V f u φ x ∂measure Ω g) = 0

variable {Ω : Region} {g : X → Mat 3} {u : X → ℝ}

theorem Metric.one (h : Metric Ω g) : Metric₁ g Ω :=
  ⟨Ω.isOpen,h.smooth.of_le (by simp),h.positive⟩

theorem Metric.symm (h : Metric Ω g) {x : X} (hx : x ∈ Ω) : (g x).IsSymm :=
  h.one.symm hx

theorem Metric.christoffel (h : Metric Ω g) {x : X} (hx : x ∈ Ω) (k i j : Fin 3) :
    Γ g k i j x = (1/2:ℝ) * ∑ l, (g x)⁻¹ k l *
      (part i (fun y => g y j l) x + part j (fun y => g y i l) x -
        part l (fun y => g y i j) x) := by
  simp_rw [RicciCoordinates.part_coord (h.one.diff hx)]
  rfl

theorem Metric.inverse_continuous (h : Metric Ω g) (i j : Fin 3) :
    ContinuousOn (fun x => (g x)⁻¹ i j) Ω :=
  (RicciCoordinates.coord_regular h.one.inverse_regular i j).continuousOn

theorem Metric.weight_measurable (h : Metric Ω g) :
    AEMeasurable (fun x => ENNReal.ofReal (density g x)) (vol Ω) :=
  (h.one.density_regular.continuousOn.aemeasurable Ω.isOpen.measurableSet).ennreal_ofReal

theorem weight_finite (g : X → Mat 3) (Ω : Region) :
    ∀ᵐ x ∂vol Ω, ENNReal.ofReal (density g x) < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem Metric.integrable_iff (h : Metric Ω g) (w : X → ℝ) :
    Integrable w (measure Ω g) ↔ Integrable (fun x => density g x * w x) (vol Ω) := by
  rw [measure,integrable_withDensity_iff_integrable_smul₀' h.weight_measurable (weight_finite g Ω)]
  simp only [density,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul]

theorem Metric.integral (h : Metric Ω g) (w : X → ℝ) :
    (∫ x, w x ∂measure Ω g) = ∫ x in (Ω : Set X), density g x * w x := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul₀ h.weight_measurable (weight_finite g Ω)]
  simp only [density,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul,vol]

end Curvature.Weighted.Geometric
