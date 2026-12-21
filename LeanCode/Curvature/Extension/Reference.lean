import Curvature.Extension.Reference.Threshold
import Curvature.Extension.Reference.Divergence

/-!
# Maximal vacuum reference data on the original Cartesian labels

Part 19, `st:reference-Rendall:setting`. The chosen extension gives the
actual metric and second form. The length distance is complete and
the intrinsic constraints hold pointwise everywhere on the whole space.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Extension.Classical.ReferenceData

local notation "I" => 𝓘(ℝ, X)

variable {c : Choices} {S : Setup c} (D : ReferenceData S)

theorem metric : IsRiemannian I (Final.metricField D.g) :=
  Final.riemannian D.fields.g_smooth D.fields.elliptic

theorem length_complete : D.metric.LengthComplete := by
  have hc : D.metric.SequentiallyComplete :=
    (Final.metric_complete D.fields.g_smooth D.fields.elliptic).2.1
  intro u h
  apply hc
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [D.metric.ofReal_dist]
  exact hN _ hm _ hn

theorem constraints : Initial.Constraints D.metric (Final.metricField D.k) := by
  have hp := Cartesian.patch D.fields.g_smooth D.fields.k_smooth D.fields.elliptic
  intro x
  refine ⟨(Cartesian.trace D.metric D.k x).trans (D.fields.trace_zero x),?_,?_⟩
  · apply (Cartesian.basis x).ext
    intro j
    rw [Cartesian.div D.metric D.fields.k_smooth hp, (D.fields.equations x).2]
    rfl
  · rw [Cartesian.scalar D.metric hp, Cartesian.norm_sq]
    exact (D.fields.equations x).1

/-- No additional data or manifold hypotheses enter the construction. -/
def maximal : MaximalData where
  M := X
  g := Final.metricField D.g
  metric := D.metric
  complete := D.length_complete
  k := Final.metricField D.k
  regular := Cartesian.entries D.fields.k_smooth
  symmetric := Final.metricField_symmetric _
  constraints := D.constraints

/-- The selected Cartesian matrices read back from the intrinsic datum. -/
theorem components (x : X) (i j : Spatial) :
    D.maximal.g x (Cartesian.basis x i) (Cartesian.basis x j) = matrixField D.g x i j ∧
    D.maximal.k x (Cartesian.basis x i) (Cartesian.basis x j) = matrixField D.k x i j :=
  ⟨Cartesian.form_entry D.g _ _ _, Cartesian.form_entry D.k _ _ _⟩

theorem bounds (x v : X) :
    (1/2:ℝ) * ‖v‖^2 ≤ D.maximal.g x v v ∧ D.maximal.g x v v ≤ (3/2:ℝ) * ‖v‖^2 := by
  change _ ≤ Final.metricField D.g x v v ∧ Final.metricField D.g x v v ≤ _
  rw [Final.metricField_apply]
  exact D.fields.elliptic x v

end Curvature.Extension.Classical.ReferenceData
