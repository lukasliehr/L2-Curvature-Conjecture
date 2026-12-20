import Curvature.Harmonic.Chart
import Curvature.Harmonic.LimitBackground

/-!
# Realizing the limiting chart distances

For `st:fd019-2:realize` the limiting pseudometric is imposed on the
disjoint union of the open balls. The quotient has the same universe as
the set of labels. No choice of a representative is needed in the charts.
-/

open Metric Set
noncomputable section

namespace Curvature.Harmonic.Realization
universe v

theorem quotient {A : Type v} {r : ℝ} (hr : 0 < r) (d : A → A → X × X → ℝ)
    (h₀ : ∀ a, ∀ x ∈ ball 0 r, d a a (x,x) = 0)
    (hs : ∀ a b, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, d a b (x,y) = d b a (y,x))
    (ht : ∀ a b c, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r,
      d a c (x,z) ≤ d a b (x,y) + d b c (y,z)) :
    ∃ (Y : Type v) (_ : MetricSpace Y) (F : A → X → Y),
      (∀ w : Y, ∃ a x, x ∈ ball (0 : X) r ∧ F a x = w) ∧
      ∀ a b, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, dist (F a x) (F b y) = d a b (x,y) := by
  classical
  let P := A × ball (0 : X) r
  letI : PseudoMetricSpace P := {
    dist := fun u w => d u.1 w.1 (u.2,w.2)
    dist_self := fun u => h₀ u.1 _ u.2.property
    dist_comm := fun u w => hs u.1 w.1 _ u.2.property _ w.2.property
    dist_triangle := fun u w z => ht u.1 w.1 z.1 _ u.2.property _ w.2.property _ z.2.property }
  let q := SeparationQuotient.mk (X := P)
  let b (x : X) : ball (0 : X) r := if h : x ∈ ball (0 : X) r then ⟨x,h⟩ else ⟨0,mem_ball_self hr⟩
  let F (a : A) (x : X) := q (a,b x)
  obtain ⟨hsurj,hd⟩ := LimitBackground.metric_quotient P
  refine ⟨SeparationQuotient P,inferInstance,F,?_,?_⟩
  · intro w
    obtain ⟨⟨a,x⟩,rfl⟩ := hsurj w
    exact ⟨a,x,x.property,by simp only [F,b,dif_pos x.property,q]⟩
  · intro a a' x hx y hy
    refine (hd (a,b x) (a',b y)).1.trans ?_
    change d a a' ((b x).val,(b y).val) = d a a' (x,y)
    simp only [b,dif_pos hx,dif_pos hy]

end Curvature.Harmonic.Realization
