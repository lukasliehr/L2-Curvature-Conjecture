import Curvature.Geometry.Current.Tensorial
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The scalar connection in the plane chart

Part 5, `st:heat-a:plane`. The real line bundle has the ordinary
differential as its covariant derivative.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.PlaneScalar

local notation "X" => Sobolev.Domain 2
local notation "I" => 𝓘(ℝ, X)

abbrev Line := Bundle.Trivial X ℝ

theorem differentiable_iff {s : ∀ x, Line x} {x : X} :
    MDifferentiableAt I ((I).prod 𝓘(ℝ,ℝ)) (fun y => TotalSpace.mk' ℝ y (s y)) x ↔
      DifferentiableAt ℝ (show X → ℝ from s) x := by
  rw [mdifferentiableAt_section I s]
  exact mdifferentiableAt_iff_differentiableAt

theorem smooth_iff {s : ∀ x, Line x} {x : X} :
    ContMDiffAt I ((I).prod 𝓘(ℝ,ℝ)) ∞ (fun y => TotalSpace.mk' ℝ y (s y)) x ↔
      ContDiffAt ℝ ∞ (show X → ℝ from s) x := by
  rw [contMDiffAt_section]
  exact contMDiffAt_iff_contDiffAt

def flat : CovariantDerivative I ℝ Line where
  toFun s := mvfderiv I (show X → ℝ from s)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      exact mvfderiv_add (differentiable_iff.mp hs).mdifferentiableAt
        (differentiable_iff.mp ht).mdifferentiableAt
    · intro s g x hs hg _
      exact mvfderiv_smul hg (differentiable_iff.mp hs).mdifferentiableAt

theorem flat_apply (s : ∀ x, Line x) (x v : X) :
    flat s x v = fderiv ℝ (show X → ℝ from s) x v := by
  change mvfderiv I (show X → ℝ from s) x v = _
  rw [mvfderiv, mfderiv_eq_fderiv]
  rfl

theorem compatible : flat.IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x Y s t _ hs ht
  let f : X → ℝ := s
  let g : X → ℝ := t
  change mvfderiv I (fun y => inner ℝ (f y) (g y)) x (Y x) =
    inner ℝ (flat s x (Y x)) (g x) + inner ℝ (f x) (flat t x (Y x))
  rw [mvfderiv,mfderiv_eq_fderiv,flat_apply,flat_apply,add_comm]
  exact fderiv_inner_apply ℝ (f := f) (g := g) (differentiable_iff.mp hs) (differentiable_iff.mp ht) (Y x : X)

set_option backward.isDefEq.respectTransparency false in
theorem regular : Current.SmoothConnection flat := by
  intro U ho
  constructor
  intro s hs
  have hd : ContDiffOn ℝ ∞ (show X → ℝ from s) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    rw [← smooth_iff]
    simpa using hs.contMDiffAt (ho.mem_nhds hx)
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_section]
  have h := (hd.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).contDiffAt (ho.mem_nhds hx)
  apply h.contMDiffAt.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext v
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, Line,
    Trivial.fiberBundle_trivializationAt', flat_apply]
  rfl

end Curvature.Heat.PlaneScalar
