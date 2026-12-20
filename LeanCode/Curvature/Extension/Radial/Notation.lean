import Curvature.Weighted.Cutoff

/-!
# Cartesian and transition conventions

Part 8, `st:Notation:conventions`. Spatial labels are zero-based in Lean.
The transition is a parameter and can be fixed independently of the data.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

abbrev X := Weighted.X
abbrev Plane := Sobolev.Domain 2
abbrev Spatial := Fin 3
abbrev Angular := Fin 2
abbrev Mode := {a : ℕ × ℤ // -(a.1 : ℤ) ≤ a.2 ∧ a.2 ≤ (a.1 : ℤ)}
abbrev Covariant (n : ℕ) := (Fin n → Spatial) → ℝ
abbrev Matrix3 := Matrix Spatial Spatial ℝ

/-- A single positive constant for a family of estimates. -/
def UniformBound {α : Type*} (A B : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, A x ≤ C * B x

/-- The two remaining coordinates after singling out the first axis. -/
def planePart (x : X) : Plane := WithLp.toLp 2 (fun i : Fin 2 => x i.succ)

/-- Each boundary point has a translated and rotated neighbourhood in which
the boundary is a smooth graph. The condition is vacuous for empty boundary. -/
def SmoothBoundary (Ω : Set X) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (R : X ≃ₗᵢ[ℝ] X) (f : Plane → ℝ) (U : Set Plane),
    R.toLinearEquiv.toLinearMap.det = 1 ∧ IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    ∀ᶠ z in 𝓝 p, planePart (R (z - p)) ∈ U ∧
      (z ∈ frontier Ω ↔ R (z - p) 0 = f (planePart (R (z - p))))

def Domain (Ω : Set X) : Prop := IsOpen Ω ∧ IsConnected Ω ∧ SmoothBoundary Ω

/-- The metric is the Cartesian identity in the standard basis. -/
def euclideanMetric : Matrix3 := 1

@[simp] theorem euclideanMetric_apply (i j : Spatial) :
    euclideanMetric i j = if i = j then 1 else 0 := Matrix.one_apply

/-- Smooth scalar transition with the two exact plateaus of `CE:eq:transfct`. -/
structure Transition where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  nonneg : ∀ t, 0 ≤ toFun t
  le_one : ∀ t, toFun t ≤ 1
  zero : ∀ {t}, t ≤ 1 / 10 → toFun t = 0
  one : ∀ {t}, 1 ≤ t → toFun t = 1

instance : CoeFun Transition (fun _ => ℝ → ℝ) := ⟨Transition.toFun⟩

def standardTransition : Transition where
  toFun x := Real.smoothTransition ((10 * x - 1) / 9)
  smooth := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  nonneg _ := Real.smoothTransition.nonneg _
  le_one _ := Real.smoothTransition.le_one _
  zero h := Real.smoothTransition.zero_of_nonpos (by linarith)
  one h := Real.smoothTransition.one_of_one_le (by linarith)

theorem standardTransition_apply (x : ℝ) :
    standardTransition x = Real.smoothTransition ((10 * x - 1) / 9) := rfl

theorem exists_transition : Nonempty Transition := ⟨standardTransition⟩

end Curvature.Extension.Radial
