import Curvature.Coulomb.TimeRecord.SpatialInput
import Curvature.Coulomb.TimeRecord.Window.Cover
import Curvature.LowReference.CrossingCoefficients

/-!
# Hypotheses of the verification on a framed phase window

For `st:a20-reference-buffer:qualitative`. The metric and the lapse of a framed product over `[0,a]`
are smooth paths in the bounded spaces, their spatial gradients and the second form are smooth paths
in the Sobolev spaces, and at each fixed time the metric tends to the Euclidean one at infinity. On
every interval of a framed cover these are the coefficient paths of the Fermi lemma. The collars of
the reference windows and the crossing coefficients satisfy the hypotheses.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Connection.Fermi (ProductPaths)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open LowReference (CoefficientBounds boundedPath_orders boundedPath_restrict framedSecond
  restrict_array restrict_second sobolevPath_orders sobolevPath_restrict)
open Optical.Lapse (Framed slab)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (metricArray secondArray)

/-- The hypotheses of `st:a20-reference-buffer:qualitative` on the metric and the lapse over
`[0,a] × ℝ³`, with the Cartesian arrays and all norms for `dx`. The order `⊤` in time stands for all
finite orders, by `window_input_iff`. The limit at infinity is assumed at each fixed time. -/
structure WindowInput {a : ℝ} (B : Framed a) (Λ ν : ℝ) : Prop where
  one_le : 1 ≤ Λ
  pos : 0 < ν
  comparison : ∀ z ∈ slab a, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖ ^ 2
  lapse : ∀ z ∈ slab a, B.n z ∈ Icc ν 1
  metric : ∀ m, BoundedPath 0 a ⊤ m (metricArray B)
  inverse : ∀ m, BoundedPath 0 a ⊤ m fun t x => (metricArray B t x)⁻¹
  lapse_path : ∀ m, BoundedPath 0 a ⊤ m fun t x => B.n (t,x)
  reciprocal : ∀ m, BoundedPath 0 a ⊤ m fun t x => (B.n (t,x))⁻¹
  metric_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient (metricArray B t)
  lapse_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient fun x : X => B.n (t,x)
  second : ∀ m, SobolevPath 0 a ⊤ m (secondArray B)
  tail : ∀ t ∈ Icc 0 a, Tendsto (fun R : ℝ => eLpNorm (fun x : X => metricArray B t x - 1) ⊤
    (volume.restrict {x : X | R < ‖x‖})) atTop (𝓝 0)

variable {a Λ ν : ℝ} {B : Framed a}

/-- The paths are assumed at every pair of finite orders `m, r`. -/
theorem window_input_iff : WindowInput B Λ ν ↔ 1 ≤ Λ ∧ 0 < ν ∧
    (∀ z ∈ slab a, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖ ^ 2) ∧
    (∀ z ∈ slab a, B.n z ∈ Icc ν 1) ∧
    (∀ m r : ℕ, BoundedPath 0 a r m (metricArray B) ∧
      BoundedPath 0 a r m (fun t x => (metricArray B t x)⁻¹) ∧
      BoundedPath 0 a r m (fun t x => B.n (t,x)) ∧
      BoundedPath 0 a r m fun t x => (B.n (t,x))⁻¹) ∧
    (∀ m r : ℕ, SobolevPath 0 a r m (fun t => classicalGradient (metricArray B t)) ∧
      SobolevPath 0 a r m (fun t => classicalGradient fun x : X => B.n (t,x)) ∧
      SobolevPath 0 a r m (secondArray B)) ∧
    ∀ t ∈ Icc 0 a, Tendsto (fun R : ℝ => eLpNorm (fun x : X => metricArray B t x - 1) ⊤
      (volume.restrict {x : X | R < ‖x‖})) atTop (𝓝 0) := by
  have hb {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → X → V} {m : ℕ} :=
    boundedPath_orders (V := V) (j := m) (f := f) B.length
  have hs {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {f : ℝ → X → V} {m : ℕ} := sobolevPath_orders (V := V) (j := m) (f := f) B.length
  constructor
  · intro h
    exact ⟨h.one_le,h.pos,h.comparison,h.lapse,fun m r =>
      ⟨hb.mp (h.metric m) r,hb.mp (h.inverse m) r,hb.mp (h.lapse_path m) r,
        hb.mp (h.reciprocal m) r⟩,fun m r =>
      ⟨hs.mp (h.metric_gradient m) r,hs.mp (h.lapse_gradient m) r,hs.mp (h.second m) r⟩,h.tail⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨h₁,h₂,h₃,h₄,fun m => hb.mpr fun r => (h₅ m r).1,fun m => hb.mpr fun r => (h₅ m r).2.1,
      fun m => hb.mpr fun r => (h₅ m r).2.2.1,fun m => hb.mpr fun r => (h₅ m r).2.2.2,
      fun m => hs.mpr fun r => (h₆ m r).1,fun m => hs.mpr fun r => (h₆ m r).2.1,
      fun m => hs.mpr fun r => (h₆ m r).2.2,h₇⟩

/-- The coefficient bounds of the crossing windows satisfy the hypotheses. Their limit at infinity
is uniform in time and also contains the gradient. -/
theorem WindowInput.of_bounds
    (h : CoefficientBounds 0 a Λ ν B.leafMetric (fun t x => B.n (t,x)) (framedSecond B)) :
    WindowInput B Λ ν where
  one_le := h.one_le
  pos := h.lower.1
  comparison z hz v := h.comparable z.1 hz.1 z.2 v
  lapse z hz := h.lapse z.1 hz.1 z.2
  metric := h.bounded_metric
  inverse := h.bounded_inverse
  lapse_path := h.bounded_lapse
  reciprocal := h.bounded_reciprocal
  metric_gradient := h.metric_path
  lapse_gradient := h.lapse_path
  second m := by
    have h₁ := h.second_path m
    simp only [LowReference.components_second] at h₁
    exact h₁
  tail t ht := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tail
      (fun _ => zero_le) fun R => ?_
    exact le_self_add.trans (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 a) =>
      eLpNorm (fun z => Terminal.components (B.leafMetric t) z - 1) ⊤
          (volume.restrict {z : X | R < ‖z‖}) +
        eLpNorm (classicalGradient (Terminal.components (B.leafMetric t))) 3
          (volume.restrict {z : X | R < ‖z‖})) t ht)

/-- On every interval of positive length the hypotheses give the coefficient paths of the Fermi
lemma. -/
theorem WindowInput.productPaths (h : WindowInput B Λ ν) {b c : ℝ} (hbc : b < c)
    (hs : Icc b c ⊆ Icc 0 a) : ProductPaths (Terminal.window B hbc hs) b c Λ ν where
  lt := hbc
  carrier := rfl
  one_le := h.one_le
  pos := h.pos
  comparable r x v := h.comparison (r.val,x) ⟨hs r.property,mem_univ _⟩ v
  lapse t ht x := h.lapse (t,x) ⟨hs ht,mem_univ _⟩
  bounded_metric r := (boundedPath_restrict B.length hbc hs (h.metric r)).congr fun t _ =>
    funext fun x => restrict_array hbc hs t x
  bounded_inverse r := (boundedPath_restrict B.length hbc hs (h.inverse r)).congr fun t _ =>
    funext fun x => congrArg (·⁻¹) (restrict_array hbc hs t x)
  bounded_lapse r := boundedPath_restrict B.length hbc hs (h.lapse_path r)
  bounded_reciprocal r := boundedPath_restrict B.length hbc hs (h.reciprocal r)
  metric_path r := (sobolevPath_restrict B.length hbc hs (h.metric_gradient r)).congr fun _ _ =>
    congrArg classicalGradient (funext fun x => restrict_array hbc hs _ x)
  lapse_path r := sobolevPath_restrict B.length hbc hs (h.lapse_gradient r)
  second_path r := (sobolevPath_restrict B.length hbc hs (h.second r)).congr fun _ ht =>
    funext fun x => restrict_second hbc hs ht x

end Curvature.Coulomb.TimeRecord
