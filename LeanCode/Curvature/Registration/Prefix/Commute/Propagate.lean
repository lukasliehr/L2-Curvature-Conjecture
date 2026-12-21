import Curvature.Registration.Prefix.Commute.Motion

/-!
# Ordered propagation of linear and quadratic identities

For `jet:commute`, a new derivative is assigned to exactly one factor.
The indices integrated against the inverse Gram matrix are fixed in the
local frame and stay out of both subwords.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)


def Holds (hg : SmoothMetric I g) (O : Set M) (F : Metric → Jet → ℝ) :=
  ∀ q ∈ O, ∀ e : Basis Slot ℝ (TangentSpace I q), F (inverse g e) (entries hg e) = 0

def Equation (hg : SmoothMetric I g) (O : Set M)
    (F : Metric → Jet → ℝ) (B : Metric → Jet → Jet → ℝ) :=
  ∀ q ∈ O, ∀ e : Basis Slot ℝ (TangentSpace I q),
    F (inverse g e) (entries hg e) = B (inverse g e) (entries hg e) (entries hg e)

include ha

theorem propagate_linear (ho : IsOpen O) {F : Metric → Jet → ℝ}
    (lin : ∀ G, LinearRule E (F G)) (h : Holds hg O F) (A : Word) :
    Holds hg O (fun G X => F G (pre A X)) := by
  induction A with
  | nil => exact h
  | cons i A ih =>
    intro p hp e
    obtain ⟨x,s,v,X,hx,hu,hX,hv,he⟩ := motion ha hg ho hp e
    have H := lin (inverse g e) ((hv i).prepend A)
    refine H.congr (Slope.const x (v i) 0) hx hu ?_
    filter_upwards [he] with y hy
    obtain ⟨q,hq,c,hc,hg'⟩ := hy
    rw [hc,← hg']
    exact ih q hq c

theorem propagate_product (ho : IsOpen O) {F : Metric → Jet → ℝ}
    {B : Metric → Jet → Jet → ℝ} (lin : ∀ G, LinearRule E (F G))
    (mul : ∀ G, ProductRule E (B G)) (h : Equation hg O F B) (A : Word) :
    ∀ q ∈ O, ∀ e : Basis Slot ℝ (TangentSpace I q),
      F (inverse g e) (pre A (entries hg e)) =
        distribute A fun P Q => B (inverse g e) (pre P (entries hg e)) (pre Q (entries hg e)) := by
  induction A with
  | nil =>
    intro p hp e
    rw [distribute_nil]
    exact h p hp e
  | cons i A ih =>
    intro p hp e
    obtain ⟨x,s,v,X,hx,hu,hX,hv,he⟩ := motion ha hg ho hp e
    have H := lin (inverse g e) ((hv i).prepend A)
    have D := ProductRule.distribute (B := B (inverse g e)) (mul (inverse g e)) A (hv i)
    rw [hX] at D
    rw [distribute_cons]
    refine H.congr D hx hu ?_
    filter_upwards [he] with y hy
    obtain ⟨q,hq,c,hc,hg'⟩ := hy
    rw [hc,← hg']
    exact ih q hq c

end Curvature.Registration.Prefix.Commute
