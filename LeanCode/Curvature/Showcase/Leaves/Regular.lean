import Curvature.Showcase.Leaves.Joint
import Curvature.Showcase.Spacetime.SmoothProduct

/-!
# Regularity in charts of the fields of a spacetime with a smooth clock

Let the normal parametrization of a temporal spacetime over `[0,T]` have the lapse `n s x`, the
metrics `γ s` and the second forms `κ s` in the labels (`Represents`). If the clock is smooth, the
lapse and the components of `γ s` and `κ s` in every chart `φ` of the maximal atlas are smooth
functions of `(s,y)` on `[0,T] × φ.target`, up to both caps, and `∂ₛ γ = -2 n κ`. The Cauchy
property is not used.
-/

open Set Filter Manifold IsManifold
open scoped ContDiff Topology

noncomputable section

universe u v w z

namespace Curvature.Showcase.Represents

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ)

include R

omit [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] in
theorem positive {s : ℝ} (hs : s ∈ Icc 0 T) (x : S) : 0 < n s x :=
  (h.slab.lapse_pos _).trans_eq (R.lapse s hs x)

variable [T2Space M] (ht : SmoothScalar I t) {φ : OpenPartialHomeomorph S E3}
    (hφ : φ ∈ maximalAtlas 𝓘₃ ∞ S)

include ht

section Charts

include hφ

/-- The lapse is smooth in every chart, up to both caps. -/
theorem smooth_lapse :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => n z.1 (φ.symm z.2)) (Icc 0 T ×ˢ φ.target) := by
  have H := (Leaves.joint_forms h P (P.smooth_of_clock h ht).1 hφ).1
  rw [R.carrier] at H
  exact H.congr fun z hz => (R.lapse z.1 hz.1 _).symm

/-- The metrics are smooth in every chart, up to both caps, as fields of bilinear forms. -/
theorem smooth_metric_form :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Atlas.coefficients φ (γ z.1).inner z.2)
      (Icc 0 T ×ˢ φ.target) := by
  have H := (Leaves.joint_forms h P (P.smooth_of_clock h ht).1 hφ).2.1
  rw [R.carrier] at H
  exact H.congr fun z hz => by rw [R.metric z.1 hz.1]

/-- The second forms are smooth in every chart, up to both caps, as fields of bilinear forms. -/
theorem smooth_second_form :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Atlas.coefficients φ (κ z.1) z.2)
      (Icc 0 T ×ˢ φ.target) := by
  have H := (Leaves.joint_forms h P (P.smooth_of_clock h ht).1 hφ).2.2
  rw [R.carrier] at H
  exact H.congr fun z hz => by rw [R.second z.1 hz.1]

/-- The components of the metrics are smooth in every chart, up to both caps. -/
theorem smooth_metric (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => comp φ (γ z.1).inner z.2 i j) (Icc 0 T ×ˢ φ.target) := by
  simp only [comp_apply]
  exact ((R.smooth_metric_form ht hφ).clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The components of the second forms are smooth in every chart, up to both caps. -/
theorem smooth_second (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => comp φ (κ z.1) z.2 i j) (Icc 0 T ×ˢ φ.target) := by
  simp only [comp_apply]
  exact ((R.smooth_second_form ht hφ).clm_apply contDiffOn_const).clm_apply contDiffOn_const

end Charts

/-- The evolution `∂ₛ γ = -2 n κ` of the metric, within the closed time interval. -/
theorem evolution {s : ℝ} (hs : s ∈ Icc 0 T) (x : S) (v w : TangentSpace 𝓘₃ x) :
    HasDerivWithinAt (fun r => (γ r).inner x v w) (-2 * n s x * κ s x v w) (Icc 0 T) s := by
  have H := (P.smooth_of_clock h ht).1.metric_evolution (R.carrier.ge hs) x v w
  rw [R.carrier] at H
  rw [← R.second s hs, ← R.lapse s hs x]
  exact H.congr (fun r hr => by rw [← R.metric r hr]; rfl) (by rw [← R.metric s hs]; rfl)

end Curvature.Showcase.Represents
