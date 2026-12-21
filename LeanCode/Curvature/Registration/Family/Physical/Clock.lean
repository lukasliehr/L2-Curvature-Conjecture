import Curvature.Registration.Family.Physical.Radius
import Curvature.Registration.BoostDerivatives.Level

/-!
# Lapse and logarithmic gradient on every scaled fibre

For `st:a2-registered-family:windows`, use the pointwise estimate
on the original leaf, even when it is a boundary fibre. The cut
preserves the logarithmic differential and rescaling multiplies its
norm by the registration radius.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.StripWindow
open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ η : ℝ} (W : StripWindow K v₀)

private theorem gradient_norm {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold S ∞ M] [IsManifold S ∞ N]
    {g : BilinearField S M} {h : BilinearField S N} (hg : IsRiemannian S g)
    (hh : IsRiemannian S h) (e : M ≃ₘ^∞⟮S,S⟯ N) (he : inducedField S S e h = g)
    {f : N → ℝ} (hf : MDifferentiable S 𝓘(ℝ,ℝ) f) (p : M) :
    let a := gradient S g (f ∘ e) p
    let b := gradient S h f (e p)
    g p a a = h (e p) b b := by
  intro a b
  have H : mfderiv S S e p a = b := by
    apply hh.nondegenerate
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,hv⟩ := (e.mfderivToContinuousLinearEquiv (by simp) p).surjective w
    change mfderiv S S e p v = w at hv
    rw [← hv,← IsometricPullback.metric_apply e he]
    unfold a b
    rw [hg.gradient_pairing,hh.gradient_pairing]
    exact mfderiv_comp_apply p (hf _) (e.mdifferentiable (by simp) _) _
  rw [IsometricPullback.metric_apply e he,H]

theorem lapse_eq (x : W.Cut) :
    lapse A W.metric W.clock x = lapse W.I W.g W.t x.val :=
  (W.unscaled.lapse_scale W.b.val W.scale x).trans
    (W.chart.lapse W.dev.space.slab.metric W.dev.space.slab.clock x)

theorem cut_log (u : W.domain) (p : Leaf W.domain W.originalClock u) :
    let s : W.J := W.domain.inclusion W.within_domain u
    let e := TimeCut.leafDiffeomorph (t := W.t) (K := W.domain) (J := W.J.toDomain)
      W.within_domain u
    (W.unscaled.level u).logLength p = W.dev.logGradientLength s (e p) := by
  intro s e
  let f := fun y : W.Original s => Real.log (lapse W.I W.g W.t y.val)
  have he : Real.log ∘ lapse A (W.chart.metric W.g) W.originalClock ∘
      (inclusion W.domain W.originalClock u) = f ∘ e :=
    funext fun y => congrArg Real.log
      (W.chart.lapse W.dev.space.slab.metric W.dev.space.slab.clock y.val)
  have hf : MDifferentiable S 𝓘(ℝ,ℝ) f := fun y =>
    ((Real.hasDerivAt_log (W.dev.leafLapse_positive s y).ne').differentiableAt.mdifferentiableAt).comp y
      ((W.dev.lapse_smooth s).mdifferentiable (by simp) y)
  have H := Boost.logLength_eq (j := inclusion W.domain W.originalClock u)
    (W.unscaled.level u).spatial W.originalClock p
  dsimp only at H
  rw [he] at H
  exact H.trans (congrArg Real.sqrt (gradient_norm (W.unscaled.level u).spatial
    (W.dev.space.slab.slice_metric s) e (W.chart.leaf_isometry W.dev.space W.within_domain u).symm hf p))

theorem log_length (u : W.times) (x : W.Slice u) :
    (W.slab.level u).logLength x =
      W.r * W.dev.logGradientLength (W.oldTime u) (W.original u x) := by
  have H := (W.unscaled.pointwise_scale W.b.val W.scale u x).2
  exact H.trans (congrArg (W.r * ·) (W.cut_log _ (W.unscaled.relabel W.b.val W.scale u x)))

theorem clock_bounds (hη : 0 < η) (hr : W.r ≤ Family.physicalRadius K
    W.window.curvature.positive η) :
    (∀ x, lapse A W.metric W.clock x ≤ 1) ∧
    ∀ u : W.times, ∀ x : W.Slice u, (W.slab.level u).logLength x ≤ η/2 := by
  have h := (Family.physical_bounds W.window.curvature.nonnegative W.window.curvature.positive
    hη W.scale hr).2.1
  constructor
  · intro x
    rw [W.lapse_eq]
    exact W.dev.leafLapse_upper W.window.end_data (W.dev.space.time x.val) ⟨x.val,rfl⟩
  · intro u x
    rw [W.log_length]
    exact (mul_le_mul_of_nonneg_left (W.dev.physical_acceleration W.window.end_data
      W.window.exterior W.window.curvature _ (W.oldTime_mem u) _) W.scale.le).trans h

end Curvature.Registration.StripWindow
