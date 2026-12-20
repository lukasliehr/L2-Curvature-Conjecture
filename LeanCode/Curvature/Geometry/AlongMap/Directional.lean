import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calculus in specified parameter directions

For `st:geometry:along-map`, all hypotheses on a field along a map are
directional. In particular mixed regularity in two directions imposes
neither pure second derivatives nor differentiability in other variables.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace Curvature.AlongMap

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def part (a : P) (f : P → E) (x : P) := lineDeriv ℝ f x a

/-- Differentiability nearby in the indicated parameter and continuity
at the base point of the field and the parameter derivative. -/
structure RegularAt (a : P) (f : P → E) (x : P) : Prop where
  continuous : ContinuousAt f x
  diff : ∀ᶠ y in 𝓝 x, LineDifferentiableAt ℝ f y a
  derivative : ContinuousAt (part a f) x

structure MixedAt (s t : P) (f : P → E) (x : P) : Prop where
  left : RegularAt s f x
  right : RegularAt t f x
  left_right : RegularAt s (part t f) x
  right_left : RegularAt t (part s f) x

variable {f g : P → E} {s t a x : P} {L : P → E →L[ℝ] F} {A : E → F}

theorem part_germ (a : P) (he : f =ᶠ[𝓝 x] g) : part a f =ᶠ[𝓝 x] part a g := by
  filter_upwards [he.eventuallyEq_nhds] with y hy using hy.lineDeriv_eq

theorem RegularAt.has (hf : RegularAt a f x) : HasLineDerivAt ℝ f (part a f x) x a :=
  hf.diff.self_of_nhds.hasLineDerivAt

theorem RegularAt.congr (hf : RegularAt a f x) (h : g =ᶠ[𝓝 x] f) : RegularAt a g x :=
  ⟨hf.continuous.congr_of_eventuallyEq h,
    (hf.diff.and h.eventuallyEq_nhds).mono fun _ hh => hh.1.congr_of_eventuallyEq hh.2,
    hf.derivative.congr_of_eventuallyEq (part_germ a h)⟩

theorem of_contDiffAt (a : P) (hf : ContDiffAt ℝ 1 f x) : RegularAt a f x := by
  have he := (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  refine ⟨hf.continuousAt,he.mono fun _ h => h.lineDifferentiableAt,?_⟩
  refine ((hf.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := a))).congr_of_eventuallyEq ?_
  exact he.mono fun _ h => h.lineDeriv_eq_fderiv

theorem line_comp {u : E} (h : HasLineDerivAt ℝ f u x a)
    (hA : DifferentiableAt ℝ A (f x)) :
    HasLineDerivAt ℝ (A ∘ f) (fderiv ℝ A (f x) u) x a := by
  have hh : HasFDerivAt A (fderiv ℝ A (f x)) (f (x + (0:ℝ) • a)) := by
    simpa using hA.hasFDerivAt
  exact hh.comp_hasDerivAt 0 h

theorem line_apply {u : E} {B : E →L[ℝ] F}
    (hL : HasLineDerivAt ℝ L B x a) (hf : HasLineDerivAt ℝ f u x a) :
    HasLineDerivAt ℝ (fun y => L y (f y)) (B (f x) + L x u) x a := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul,add_zero] using hL.clm_apply hf

theorem line_add {u v : E} (hf : HasLineDerivAt ℝ f u x a)
    (hg : HasLineDerivAt ℝ g v x a) :
    HasLineDerivAt ℝ (fun y => f y + g y) (u+v) x a :=
  HasDerivAt.add hf hg

theorem RegularAt.part_comp (hf : RegularAt a f x) (hA : ContDiffAt ℝ 1 A (f x)) :
    part a (A ∘ f) =ᶠ[𝓝 x] fun y => fderiv ℝ A (f y) (part a f y) := by
  filter_upwards [hf.diff,hf.continuous.eventually (hA.eventually (by simp))] with y hy hA'
  exact (line_comp hy.hasLineDerivAt (hA'.differentiableAt (by simp))).lineDeriv

theorem RegularAt.comp (hf : RegularAt a f x) (hA : ContDiffAt ℝ 1 A (f x)) :
    RegularAt a (A ∘ f) x := by
  refine ⟨hA.continuousAt.comp hf.continuous,?_,
    (((hA.continuousAt_fderiv (by simp)).comp hf.continuous).clm_apply hf.derivative
      ).congr_of_eventuallyEq (hf.part_comp hA)⟩
  filter_upwards [hf.diff,hf.continuous.eventually (hA.eventually (by simp))] with y hy hA'
  exact (line_comp hy.hasLineDerivAt (hA'.differentiableAt (by simp))).lineDifferentiableAt

theorem RegularAt.part_apply (hL : RegularAt a L x) (hf : RegularAt a f x) :
    part a (fun y => L y (f y)) =ᶠ[𝓝 x] fun y => part a L y (f y) + L y (part a f y) := by
  filter_upwards [hL.diff,hf.diff] with y hy hy'
  exact (line_apply hy.hasLineDerivAt hy'.hasLineDerivAt).lineDeriv

theorem RegularAt.apply (hL : RegularAt a L x) (hf : RegularAt a f x) :
    RegularAt a (fun y => L y (f y)) x := by
  refine ⟨hL.continuous.clm_apply hf.continuous,?_,
    ((hL.derivative.clm_apply hf.continuous).add (hL.continuous.clm_apply hf.derivative)
      ).congr_of_eventuallyEq (hL.part_apply hf)⟩
  filter_upwards [hL.diff,hf.diff] with y hy hy'
  exact (line_apply hy.hasLineDerivAt hy'.hasLineDerivAt).lineDifferentiableAt

theorem RegularAt.add (hf : RegularAt a f x) (hg : RegularAt a g x) :
    RegularAt a (fun y => f y + g y) x := by
  refine ⟨hf.continuous.add hg.continuous,?_,
    (hf.derivative.add hg.derivative).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.diff,hg.diff] with y hy hy'
    exact (line_add hy.hasLineDerivAt hy'.hasLineDerivAt).lineDifferentiableAt
  · filter_upwards [hf.diff,hg.diff] with y hy hy'
    exact (line_add hy.hasLineDerivAt hy'.hasLineDerivAt).lineDeriv

theorem MixedAt.symm (h : MixedAt s t f x) : MixedAt t s f x :=
  ⟨h.right,h.left,h.right_left,h.left_right⟩

theorem MixedAt.congr (hf : MixedAt s t f x) (h : g =ᶠ[𝓝 x] f) : MixedAt s t g x :=
  ⟨hf.left.congr h,hf.right.congr h,hf.left_right.congr (part_germ t h),
    hf.right_left.congr (part_germ s h)⟩

theorem MixedAt.comp (hf : MixedAt s t f x) (hA : ContDiffAt ℝ 2 A (f x)) :
    MixedAt s t (A ∘ f) x := by
  have h₁ := hA.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have h₂ : ContDiffAt ℝ 1 (fderiv ℝ A) (f x) := hA.fderiv_right (by norm_num)
  exact ⟨hf.left.comp h₁,hf.right.comp h₁,
    ((hf.left.comp h₂).apply hf.left_right).congr (hf.right.part_comp h₁),
    ((hf.right.comp h₂).apply hf.right_left).congr (hf.left.part_comp h₁)⟩

theorem MixedAt.apply (hL : MixedAt s t L x) (hf : MixedAt s t f x) :
    MixedAt s t (fun y => L y (f y)) x :=
  ⟨hL.left.apply hf.left,hL.right.apply hf.right,
    ((hL.left_right.apply hf.left).add (hL.left.apply hf.left_right)).congr
      (hL.right.part_apply hf.right),
    ((hL.right_left.apply hf.right).add (hL.right.apply hf.right_left)).congr
      (hL.left.part_apply hf.left)⟩

end Curvature.AlongMap
