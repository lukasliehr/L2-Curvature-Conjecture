import Curvature.Optical.CutTrace.Weak
import Curvature.Optical.Hodge.Analysis.Leaf
import Curvature.Analysis.MatrixEstimates

/-!
# Slice and family data for the massive Hodge estimates

Definitions 76.6 and 76.7 (`st:a16-massive:setting`, `st:ff110-1:data`).
The metric has no prescribed comparison constant before the smallness
condition. Derivative arrays have Euclidean square-sum norms and the
curvature term is the classical spatial distribution J times K.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Heat.Parameter (Time)
open Heat.Plane (Mat)
open Sobolev (axis classicalGradient)

/-- An oriented plane in its given global coordinates. -/
structure Plane where
  g : X → Chart.Form X
  smooth : ContDiff ℝ ∞ g
  metric : IsRiemannian 𝓘(ℝ,X) (fun x => g x)
  e : X → Basis₂
  regular : ∀ i, ContDiff ℝ ∞ (fun x => e x i)
  ortho : ∀ x i j, g x (e x i) (e x j) = if i = j then 1 else 0
  oriented : ∀ x, 0 < (Tensor.transition (e x) basis).det

namespace Plane

variable (P : Plane)

def matrix (x : X) : Mat := Matrix.of fun i j => P.g x (axis i) (axis j)
def frame (x : X) : Mat := Tensor.transition (P.e x) basis
def inverseFrame (x : X) : Mat := Tensor.transition basis (P.e x)
def J (x : X) := √(P.matrix x).det
def area := (volume : Measure X).withDensity fun x => ENNReal.ofReal (P.J x)
def rotation (x v : X) :=
  P.g x (fderiv ℝ (fun y => P.e y 0) x v +
    Chart.christoffel P.g x v (P.e x 0)) (P.e x 1)
def Γ (x : X) : X := WithLp.toLp 2 fun i => P.rotation x (axis i)
def gauss (x : X) :=
  Chart.curvatureValue P.g x (P.e x 0) (P.e x 1) (P.e x 0) (P.e x 1)
def weightedGauss (x : X) := P.J x * P.gauss x

def deviation :=
  eLpNorm (fun x => P.matrix x - 1) ⊤ volume + eLpNorm (fun x => P.frame x - 1) ⊤ volume

def first :=
  eLpNorm (classicalGradient P.matrix) 2 volume + eLpNorm (classicalGradient P.frame) 2 volume +
  eLpNorm P.Γ 2 volume + eLpNorm P.Γ 4 volume + CutTrace.size (-(1/2)) P.weightedGauss

structure Bounds (C₀ h η : ℝ) : Prop where
  one : 1 ≤ C₀
  ray : h ∈ Icc 0 1
  size : η ∈ Icc 0 1
  close : P.deviation ≤ ENNReal.ofReal (C₀ * (h+η))
  derivative : P.first ≤ ENNReal.ofReal (C₀ * η)

end Plane

structure Slice (C₀ h η : ℝ) extends Plane where
  bounds : toPlane.Bounds C₀ h η

structure Small (C₀ h η : ℝ) extends Slice C₀ h η where
  small : h + η ≤ (2 * C₀)⁻¹

/-- At each time in the interval the slice is the specified one.
The total representatives are used only to express joint regularity. -/
structure Family (C₀ h η s : ℝ) where
  time : s ∈ Ioc 0 1
  slice : Time s → Small C₀ h η
  g : ℝ × X → Chart.Form X
  e : ℝ → X → Basis₂
  metric : ContDiffOn ℝ ∞ g (Icc 0 s ×ˢ univ)
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (Icc 0 s ×ˢ univ)
  g_eq : ∀ (t : Time s) x, g (t,x) = (slice t).g x
  e_eq : ∀ t : Time s, e t = (slice t).e

namespace Small

variable {C₀ h η : ℝ} (D : Small C₀ h η)

def constant : Family C₀ h η 1 where
  time := ⟨zero_lt_one,le_rfl⟩
  slice _ := D
  g z := D.g z.2
  e _ := D.e
  metric := D.smooth.comp_contDiffOn contDiffOn_snd
  smooth i := (D.regular i).comp_contDiffOn contDiffOn_snd
  g_eq _ _ := rfl
  e_eq _ := rfl

theorem constant_zero : D.constant.slice ⟨0,left_mem_Icc.mpr zero_le_one⟩ = D := rfl

end Small
end Curvature.Optical.Massive
