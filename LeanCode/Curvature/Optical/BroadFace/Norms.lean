import Curvature.Optical.BroadFace.Forms

/-!
# Area, coordinate measures and section norms on a broad face

For `st:fm096-1:broad-face`, use the induced area for the cap terms,
Lebesgue measure in both parameters for the bulk, and the time norm
first for the ray bound. All sizes are extended so that imposing an
upper bound by a finite real number includes the finiteness assertion.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (SlabField Basis₂ basis frameLength spatialGradient)
open Heat.Plane (Mat)
open Sobolev (axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {r q : ℕ}

def J (z : ℝ × X) : ℝ := (H.P z.1).ρ z.2

def area (t : ℝ) : Measure X := (H.P t).μ

theorem area_eq (t : ℝ) :
    H.area t = volume.withDensity (fun y => ENNReal.ofReal (H.J (t,y))) := rfl

theorem area_metric (t : ℝ) :
    (H.P t).riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) = H.area t :=
  (H.P t).volume_eq

def length (F : SlabField r q) (z : ℝ × X) : ℝ :=
  Tensor.metricNorm ((H.P z.1).riemannian.flat z.2) (F z)

def gradient (F : SlabField r q) : SlabField r (q+1) :=
  fun z => spatialGradient (H.P z.1) (fun y => F (z.1,y)) z.2

def bulk (F : SlabField r q) : ℝ≥0∞ := eLpNorm (H.length F) 2 (Sharp.slab s)

def E₁ (F : SlabField r q) : ℝ≥0∞ := H.bulk (H.Dt F) + H.bulk (H.gradient F) + H.bulk F

def cap (F : SlabField r q) (p : ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun y => H.length F (0,y)) p (H.area 0)

def ordinary (F : SlabField r q) : ℝ≥0∞ := H.E₁ F + H.cap F 2 + H.cap F 4

def Q (F : SlabField r q) : ℝ≥0∞ := Sharp.Q s (H.length F)

/-- The three free indices of the spatial derivative all use Cartesian
square sums. The two matrix indices use the Frobenius norm. -/
def initialGradient (y : X) : PiLp 2 (fun _ : Fin 2 => Mat) :=
  WithLp.toLp 2 (fun i => fderiv ℝ (H.P 0).matrix y (axis i))

def initialMatrix (e : X → Basis₂) (y : X) : Mat := Tensor.transition (e y) basis

def initialSize (e : X → Basis₂) : ℝ≥0∞ :=
  eLpNorm (fun y => (H.P 0).matrix y - 1) ⊤ volume +
  eLpNorm H.initialGradient 2 volume +
  eLpNorm (fun y => initialMatrix e y - 1) ⊤ volume +
  (eLpNorm (frameLength (H.P 0) e) 2 (H.area 0) +
    eLpNorm (frameLength (H.P 0) e) 4 (H.area 0))

end Curvature.Optical.BroadFace.Chart
