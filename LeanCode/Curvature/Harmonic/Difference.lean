import Curvature.Harmonic.WeakMetric
import Curvature.Sobolev.RealInteger

/-!
# Scalar differences for the harmonic Ricci equation

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`). All nine entries use the
same translation, with the positive step tending to zero. Sobolev membership
is imposed on the class of an actual representative. The bound on a family
is only required for sufficiently small steps.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference

abbrev Scalar := X 3 → ℝ

/-- A whole-space scalar representative with weak derivatives through order n. -/
structure Regular (n : ℕ) (f : Scalar) : Prop where
  mem : MemLp f 2 volume
  partials : Sobolev.HasL2Partials n (mem.toLp f)

/-- A forward difference along one of the three coordinate axes. -/
def diff (e : Fin 3) (h : ℝ) (f : Scalar) (x : X 3) : ℝ :=
  h⁻¹ * (f (x + h • axis e) - f x)

/-- Use the same step and coordinate at every iteration. -/
def delta (e : Fin 3) (h : ℝ) (j : ℕ) (f : Scalar) : Scalar :=
  (diff e h)^[j] f

@[simp] theorem delta_zero (e : Fin 3) (h : ℝ) (f : Scalar) : delta e h 0 f = f := rfl

theorem delta_succ (e : Fin 3) (h : ℝ) (j : ℕ) (f : Scalar) :
    delta e h (j+1) f = diff e h (delta e h j f) :=
  Function.iterate_succ_apply' _ _ _

/-- An Lᵖ estimate with a possibly step-dependent factor. -/
def Controlled (μ : Measure (X 3)) (p : ℝ≥0∞) (b : ℝ → ℝ) (u : ℝ → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    MemLp (u h) p μ ∧ (eLpNorm (u h) p μ).toReal ≤ C * b h

abbrev Uniform (μ : Measure (X 3)) (p : ℝ≥0∞) (u : ℝ → Scalar) :=
  Controlled μ p (fun _ => 1) u

/-- A global weak scalar jet in ordered derivative slots. -/
structure Jet₂ (f : Scalar) (F : Fin 3 → Scalar) (H : Fin 3 → Fin 3 → Scalar) : Prop where
  mem : MemLp f 2 volume
  first : ∀ a, MemLp (F a) 2 volume
  second : ∀ a b, MemLp (H a b) 2 volume
  weak₁ : ∀ a, Sobolev.HasWeakDeriv volume ⊤ [axis a] f (F a)
  weak₂ : ∀ a b, Sobolev.HasWeakDeriv volume ⊤ [axis a] (F b) (H a b)

/-- Sum of the L² norms of the nine ordered scalar Hessian entries. -/
def secondSize (H : Fin 3 → Fin 3 → Scalar) : ℝ :=
  ∑ a, ∑ b, (eLpNorm (H a b) 2 volume).toReal

end Curvature.RicciCoordinates.Difference
