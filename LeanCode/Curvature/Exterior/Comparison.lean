import Curvature.Exterior.Input
import Curvature.Exterior.ModelNorm
import Curvature.Exterior.Rescale.Affine
import Curvature.Graph.AmbientSmooth

/-!
# Rescaled exterior comparison charts

Definition 70.4 (`st:fd094-1:chart`). The motion and velocity are
measured in target coordinates. The map need only be a local isometry.
At either cap its differential is the within-derivative of the actual
map on the source cylinder.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector Sym point spacePart metric eta)
open Einstein.BottomConstraints (domain ambient coefficients)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}

def width (f : Fields) (j : ℕ) := f.S / lengthScale (radius j)
def source (f : Fields) (j : ℕ) := domain (width f j) (ball (0:SpatialVector) (1/2))
def target (τ : ℝ) := domain τ (ball (0:SpatialVector) (5/4))
def scaledMetric (f : Fields) (j : ℕ) (c : SpatialVector) :=
  ambient (f.n ∘ placement (radius j) c) (f.g ∘ placement (radius j) c)
def scaledNormal (f : Fields) (j : ℕ) (c : SpatialVector) :=
  Einstein.BottomConstraints.normal (f.n ∘ placement (radius j) c)

def velocity (f : Fields) (j : ℕ) (c : SpatialVector) (F : X → X) (z : X) :=
  fderivWithin ℝ F (source f j) z (scaledNormal f j c z)

structure Comparison (p : Parameters) (η : ℝ) (f : Fields) (j : ℕ) (c : SpatialVector)
    (τ M : ℝ) (C : ℕ → ℝ) where
  input : Input p η f
  large : radius p.jIn ≤ radius j
  centre : c ∈ buffer (radius j) 0
  time : 0 < τ
  size : 1 ≤ M
  costs : ∀ q, 0 < C q
  O : Set X
  opened : IsOpen O
  contains : target τ ⊆ O
  G : X → Sym 4
  smooth : ContDiffOn ℝ ∞ G O
  signature : ∀ z ∈ O, Symmetric.negativeIndex (G z).val = 1 ∧
    Symmetric.positiveIndex (G z).val = 3 ∧ Einstein.futureTimelike (G z) (Pi.single 0 1)
  small : ∀ q, modelNorm τ q (fun z => G z - eta) ≤ ENNReal.ofReal (C q * f.amplitude j)
  F : X → X
  map : Graph.AmbientSmooth (source f j) (target τ) F
  bottom : ∀ y ∈ ball (0:SpatialVector) (1/2), F (point 0 y) = point 0 y
  isometry : ∀ z ∈ source f j, ∀ u v : X,
    metric G (F z) (fderivWithin ℝ F (source f j) z u) (fderivWithin ℝ F (source f j) z v) =
      scaledMetric f j c z u v
  initial : ∀ y ∈ ball (0:SpatialVector) (1/2), velocity f j c F (point 0 y) = axis 0
  bounded : ∀ z ∈ source f j, ‖velocity f j c F z‖ ≤ M
  motion : ∀ z ∈ source f j, ‖F z - point 0 (spacePart z)‖ ≤ M * z 0

namespace Comparison

variable (d : Comparison p η f j c τ M C) {z : X}

def V := velocity f j c d.F

include d

theorem positive : 0 < width f j :=
  div_pos d.input.geometry.duration (scale_pos (radius_pos j))

theorem short : width f j ≤ 2 := by
  rw [width,div_le_iff₀ (scale_pos (radius_pos j)),lengthScale]
  linarith [p.inner,d.large,d.input.time]

theorem unique : UniqueDiffOn ℝ (source f j) :=
  Einstein.BottomConstraints.domain_unique d.positive isOpen_ball

omit d in
theorem physical (hz : z ∈ source f j) : placement (radius j) c z ∈ f.D :=
  Rescale.maps_domain _ (radius_pos j) c (show z ∈ domain (width f j) univ from
    ⟨hz.1,mem_univ _⟩)

theorem invertible (hz : z ∈ source f j) : (fderivWithin ℝ d.F (source f j) z).IsInvertible := by
  have hp := d.input.geometry.positive _ (physical (c := c) hz)
  have he := d.input.geometry.definite _ (physical (c := c) hz)
  have hi : (scaledMetric f j c z).IsInvertible :=
    RicciCoordinates.form_invertible (Einstein.det_ne_zero
      (Einstein.BottomConstraints.coefficients_regular hp he))
  suffices hh : Function.Injective (fderivWithin ℝ d.F (source f j) z) from
    ⟨(LinearEquiv.ofInjectiveEndo (fderivWithin ℝ d.F (source f j) z).toLinearMap hh).toContinuousLinearEquiv,rfl⟩
  intro u v h
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro w
  rw [← d.isometry z hz,← d.isometry z hz,h]

end Comparison
end Curvature.Exterior
