import Curvature.Einstein.ConeUniqueness.Gauge
import Curvature.Einstein.ConeUniqueness.Metric

/-!
# Gauge and metric uniqueness on smooth signed cones

Lemma 27.45 (`st:a3-end-wave:cones`). Each metric may be defined
on its own relative neighbourhood of the closed cone. The reflected
linear problem uses the causal speed of the principal metric only.
`Data.metric_unique_open` gives the open-domain version for harmonic
comparison in registration, requiring the reduced equations only
strictly on the indicated side.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

theorem causal_form (g : X → Sym 4) (x : X) (v : Eucl 3) :
    metric g x (point 1 v) (point 1 v) =
      dotProduct (prepend 1 v.ofLp) ((g x).val.mulVec (prepend 1 v.ofLp)) := by
  rw [metric,RicciCoordinates.field,RicciCoordinates.form_apply]
  change ∑ i, ∑ j, (g x).val i j * ((point 1 v) i * (point 1 v) j) =
    dotProduct (point 1 v).ofLp ((g x).val.mulVec (point 1 v).ofLp)
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Data
variable (K : Data) {W V : Set X} {g h : X → Sym 4} {A A' : Region}

def CausalBound (g : X → Sym 4) : Prop :=
  ∀ x ∈ K.closed, ∀ v : Eucl 3, metric g x (point 1 v) (point 1 v) ≤ 0 → ‖v‖ ≤ K.speed

theorem speed_of_causal (h : K.CausalBound g) : K.Speed g :=
  fun x hx v hv => h x hx v ((causal_form g x v).trans hv).le

/-- Part (1), with the time derivatives of the gauge taken within
the actual relative neighbourhood. -/
theorem gauge_unique (ho : IsOpen W) (hs : K.closed ⊆ K.side ∩ W)
    (hg : ContDiffOn ℝ ∞ g (K.side ∩ W)) (hd : MapsTo g (K.side ∩ W) A.carrier)
    (he : ∀ x ∈ K.side ∩ W, reducedWithinAt (K.side ∩ W) g x)
    (hv : K.CausalBound g)
    (h₀ : ∀ y ∈ ball K.center K.radius, ∀ i, CWithin (K.side ∩ W) g i (point 0 y) = 0)
    (h₁ : ∀ y ∈ ball K.center K.radius, ∀ i,
      fderivWithin ℝ (CWithin (K.side ∩ W) g i) (K.side ∩ W) (point 0 y) (axis 0) = 0) :
    ∀ x ∈ K.closed, ∀ i, CWithin (K.side ∩ W) g i x = 0 :=
  K.gauge_vanishes hs (K.uniqueDiff ho) (K.dense ho) hg (fun _ hx => A.unit (hd hx)) he
    (fun _ hx => A.subset (hd (hs hx))) (K.speed_of_causal hv) h₀ h₁

/-- Part (2). There is no need to identify the regions or the two
neighbourhoods in advance. The second metric supplies no principal
coefficients in the equation of the difference. -/
theorem metric_unique_relative (ho : IsOpen W) (hs : K.closed ⊆ K.side ∩ W)
    (hg : ContDiffOn ℝ ∞ g (K.side ∩ W)) (hd : MapsTo g (K.side ∩ W) A.carrier)
    (he : ∀ x ∈ K.side ∩ W, reducedWithinAt (K.side ∩ W) g x)
    (ho' : IsOpen V) (hs' : K.closed ⊆ K.side ∩ V)
    (hh : ContDiffOn ℝ ∞ h (K.side ∩ V)) (hd' : MapsTo h (K.side ∩ V) A'.carrier)
    (he' : ∀ x ∈ K.side ∩ V, reducedWithinAt (K.side ∩ V) h x)
    (hv : K.CausalBound g) (h₀ : ∀ y ∈ ball K.center K.radius, g (point 0 y) = h (point 0 y))
    (h₁ : ∀ y ∈ ball K.center K.radius,
      jetWithin (K.side ∩ W) g (point 0 y) 0 = jetWithin (K.side ∩ V) h (point 0 y) 0) :
    EqOn g h K.closed := by
  have heq : (K.side ∩ W) ∩ (K.side ∩ V) = K.side ∩ (W ∩ V) := by
    ext x; simp only [mem_inter_iff]; tauto
  have hu := K.uniqueDiff (ho.inter ho')
  have hc := K.dense (ho.inter ho')
  rw [← heq] at hu hc
  exact K.metric_unique_two hs hs' hu hc hg (fun _ hx => A.unit (hd hx)) he
    hh (fun _ hx => A'.unit (hd' hx)) he' (fun _ hx => A.subset (hd (hs hx)))
    (K.speed_of_causal hv) h₀ h₁

end Data
end Curvature.Einstein.Cone
