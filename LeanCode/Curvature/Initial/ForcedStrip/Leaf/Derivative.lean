import Curvature.Initial.ForcedStrip.Leaf.Estimates.Complex

/-!
# Leaf gradient, divergence and the scalar Hessian

Item (P3)(vi) of `st:initial-angular:setting`. The output of the
gradient is an ambient tangent vector with Cartesian components.
Divergence acts on the closure of compact tangent tests. Both
operators agree with ordinary differentiation on smooth inputs
whenever the input is in the indicated Sobolev domain. Only the
smooth Hessian estimate is required.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (Horizontal leafLp)

abbrev CVec := Components (Fin 3)

def vectorPart (proj : ℂ → ℝ) (v : CVec) (x : Ambient) : Ambient :=
  WithLp.toLp 2 fun i => proj (v i x)

variable (F : Phase) (g : Field) (w : Sphere) (s : ℝ)

def gradient (φ : Ambient → ℂ) : CVec := fun i x =>
  (F.dP g w (Complex.re ∘ φ) x i : ℂ) +
    Complex.I * (F.dP g w (Complex.im ∘ φ) x i : ℂ)

def divergence (v : CVec) (x : Ambient) : ℂ :=
  (F.divP g w (vectorPart Complex.re v) x : ℂ) +
    Complex.I * (F.divP g w (vectorPart Complex.im v) x : ℂ)

def hessianSize (φ : Ambient → ℂ) (x : Ambient) :=
  combined (F.hessianLength g w (Complex.re ∘ φ) x)
    (F.hessianLength g w (Complex.im ∘ φ) x)

def Tangent (v : CVec) : Prop :=
  ∀ x ∈ F.P w s, F.du w x (vectorPart Complex.re v x) = 0 ∧
    F.du w x (vectorPart Complex.im v x) = 0

def tests (ρ : ℝ) : Set (Row (Fin 3) ρ) :=
  {z | ∃ v : CVec, TestRow F w s v ∧ Tangent F w s v ∧ RepresentsC F w s v z}

def tangentSpace (ρ : ℝ) : Submodule ℂ (Row (Fin 3) ρ) :=
  (Submodule.span ℂ (tests F w s ρ)).topologicalClosure

theorem mem_tangentSpace {ρ : ℝ} {z : Row (Fin 3) ρ} (hz : z ∈ tests F w s ρ) :
    z ∈ tangentSpace F w s ρ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hz)

/-- Complex-linear extension with the sum of the three output norms.
The input is scalar. -/
def GradientExtension (CL ρ : ℝ) : Prop :=
  ∃ D : Horizontal ρ →L[ℂ] Row (Fin 3) (ρ-1),
    (∀ z, rowSize (D z) ≤ ENNReal.ofReal CL * ‖z‖ₑ) ∧
    ∀ φ : Ambient → ℂ, Smooth F w s φ → ∀ z : Horizontal ρ,
      Norms.Represents (pull F w s φ) z →
        RepresentsC F w s (gradient F g w φ) (D z)

/-- The domain has the subspace topology from the Cartesian
components. Its quantitative norm is the sum of those norms. -/
def DivergenceExtension (CL ρ : ℝ) : Prop :=
  ∃ D : tangentSpace F w s ρ →L[ℂ] Horizontal (ρ-1),
    (∀ z, ‖D z‖ₑ ≤ ENNReal.ofReal CL * rowSize z.val) ∧
    ∀ v : CVec, SmoothRow F w s v → Tangent F w s v →
      ∀ z : tangentSpace F w s ρ, RepresentsC F w s v z.val →
        Norms.Represents (pull F w s (divergence F g w v)) (D z)

structure Derivative (CL : ℝ) (g : Field) (F : Phase) : Prop where
  gradient : ∀ w s, s ∈ times 2 → ∀ ρ ∈ Icc (-1/2:ℝ) 2,
    GradientExtension F g w s CL ρ
  divergence : ∀ w s, s ∈ times 2 → ∀ ρ ∈ Icc (-1/2:ℝ) (3/2),
    DivergenceExtension F g w s CL ρ
  divergence_classical : ∀ w s, s ∈ times 2 → ∀ ρ ∈ Icc (-1/2:ℝ) (3/2),
    ∀ v : CVec, SmoothRow F w s v → Tangent F w s v → hRow F w s ρ v < ⊤ →
      hSize F w s (ρ-1) (Leaf.divergence F g w v) ≤ ENNReal.ofReal CL * hRow F w s ρ v
  hessian : ∀ w s, s ∈ times 2 → ∀ φ : Ambient → ℂ,
    Smooth F w s φ → hSize F w s 2 φ < ⊤ →
      leafLp F g w s 2 (hessianSize F g w φ) ≤ ENNReal.ofReal CL * hSize F w s 2 φ

theorem Derivative.gradient_classical {CL : ℝ} (h : Derivative CL g F)
    (hs : s ∈ times 2) {ρ : ℝ} (hρ : ρ ∈ Icc (-1/2:ℝ) 2)
    {φ : Ambient → ℂ} (hφ : Smooth F w s φ) (hf : hSize F w s ρ φ < ⊤) :
    hRow F w s (ρ-1) (Leaf.gradient F g w φ) ≤ ENNReal.ofReal CL * hSize F w s ρ φ := by
  obtain ⟨z,hz⟩ := Norms.finite_iff.mp hf.ne
  obtain ⟨D,hD,he⟩ := h.gradient w s hs ρ hρ
  rw [hRow_eq F w s (he _ hφ z hz),hSize,hz.size_eq]
  exact hD z

end Curvature.Initial.ForcedStrip.Leaf
