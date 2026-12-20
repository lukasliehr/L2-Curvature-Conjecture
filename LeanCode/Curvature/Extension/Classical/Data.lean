import Curvature.Extension.Classical.Norms
import Curvature.Extension.Radial.Adjoint
import Curvature.Weighted.WeakCalculus.Classical
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Classical Cartesian constraints and admissible ball data

Definition 42.1, `st:classical-extension:notation` (part08.tex, lines 70–180).
The formulas use all three Cartesian indices, with the derivative indices
written explicitly. The same expressions accept weak partial derivatives
on a fixed open set in Definition 42.2.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

def eSym : ↥Sym := ⟨e, e_symmetric⟩

def matrixField (u : X → Sym) (x : X) := entries (u x).val

def metricTrace (g k : X → Matrix3) (x : X) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * k x i j

def normKsq (g k : X → Matrix3) (x : X) : ℝ :=
  ∑ i, ∑ a, ∑ j, ∑ b, (g x)⁻¹ i a * (g x)⁻¹ j b * k x i j * k x a b

abbrev Partial := Spatial → (X → ℝ) → X → ℝ

def christoffel (d : Partial) (g : X → Matrix3) (a i j : Spatial) (x : X) : ℝ :=
  1 / 2 * ∑ l, (g x)⁻¹ a l *
    (d i (fun y => g y j l) x + d j (fun y => g y i l) x - d l (fun y => g y i j) x)

def scalarCurvature (d : Partial) (g : X → Matrix3) (x : X) : ℝ :=
  let Γ := christoffel d g
  ∑ l, ∑ j, (g x)⁻¹ l j * ((∑ i, (d i (Γ i j l) x - d j (Γ i i l) x)) +
    ∑ i, ∑ a, (Γ i i a x * Γ a j l x - Γ i j a x * Γ a i l x))

def divergence (d : Partial) (g k : X → Matrix3) (x : X) : X :=
  let Γ := christoffel d g
  WithLp.toLp 2 fun j => ∑ i, ∑ l, (g x)⁻¹ i l *
    (d i (fun y => k y l j) x - ∑ a, (Γ a i l x * k x a j + Γ a i j x * k x l a))

def Positive (g : X → Matrix3) (U : Set X) : Prop :=
  ∀ x ∈ U, (g x).PosDef

/-- Smooth total representatives restricted to the given neighbourhood.
Membership of the targets in `Sym` is part of their type. -/
structure Data where
  domain : Region
  contains : closedBall (0 : X) 1 ⊆ (domain : Set X)
  g : X → Sym
  k : X → Sym
  g_smooth : ContDiffOn ℝ (∞ : ℕ∞ω) g domain
  k_smooth : ContDiffOn ℝ (∞ : ℕ∞ω) k domain
  positive : Positive (matrixField g) domain
  trace_zero : ∀ x ∈ (B 1 : Set X), metricTrace (matrixField g) (matrixField k) x = 0
  div_zero : ∀ x ∈ (B 1 : Set X), divergence Radial.partial₁ (matrixField g) (matrixField k) x = 0
  scalar : ∀ x ∈ (B 1 : Set X), scalarCurvature Radial.partial₁ (matrixField g) x =
    normKsq (matrixField g) (matrixField k) x

theorem unitBall_subset : (B 1 : Set X) ⊆ closedBall (0 : X) 1 :=
  fun _ hx => mem_closedBall_iff_norm.mpr (by rw [sub_zero]; exact le_of_lt hx)

/-- Smoothness is only required on the neighbourhood of the closed ball. -/
theorem finite_ball_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Region} {f : X → E} (hU : closedBall (0 : X) 1 ⊆ (U : Set X))
    (hf : ContDiffOn ℝ (∞ : ℕ∞ω) f U) (s : ℕ) : MemSobolev (B 1) s f := by
  have hc : ContDiffOn ℝ s f U := hf.of_le (by exact_mod_cast (le_top : (s : ℕ∞) ≤ ⊤))
  have hs := unitBall_subset.trans hU
  refine ⟨classical_localSobolev (hc.mono hs), unweightedNorm_finite_iff.mpr fun α => ?_⟩
  have ha := Weighted.mem_indices.mp α.property
  have hw := (Sobolev.classical_weak (U := B 1) (hc.mono hs) α.val ha).1
  have hd := (Sobolev.directional_contDiffOn (k := 0)
    (vs := Sobolev.coordinateDirections α.val) U.isOpen hc
      (by simpa [degree] using ha)).continuousOn
  rw [eLpNorm_congr_ae (derivative_unique hw)]
  exact ((Sobolev.memLp_two_of_continuousOn (μ := volume) hd hU
    (isCompact_closedBall _ _)).mono_measure (Measure.restrict_mono_set _ unitBall_subset)).2

namespace Data

variable (d : Data)

def perturbation (x : X) := d.g x - eSym

def D (m : ℕ) : ℝ≥0∞ :=
  unweightedNorm (B 1) (m + 2) d.perturbation + unweightedNorm (B 1) (m + 1) d.k

def δ : ℝ≥0∞ := d.D 0

theorem perturbation_smooth : ContDiffOn ℝ (∞ : ℕ∞ω) d.perturbation d.domain :=
  d.g_smooth.sub contDiffOn_const

theorem D_finite (m : ℕ) : d.D m < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(finite_ball_data d.contains d.perturbation_smooth _).2,
    (finite_ball_data d.contains d.k_smooth _).2⟩

theorem δ_finite : d.δ < ⊤ := d.D_finite 0

end Data
end Curvature.Extension.Classical
