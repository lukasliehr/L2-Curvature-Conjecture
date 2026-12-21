import Curvature.Introduction.Maximal.Constraints

/-!
# Maximal vacuum initial data

Definition 1.5 (`def:maximal-data`). The labels of a datum are its
points. Its Borel structure is determined by the topology. Neither an
asymptotic chart nor finiteness of any global size is part of the datum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)

universe u

local notation "I" => 𝓘(ℝ, X)

structure MaximalData where
  M : Type u
  [topology : TopologicalSpace M]
  [charts : ChartedSpace X M]
  [smooth : IsManifold I ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [connected : ConnectedSpace M]
  g : BilinearField I M
  metric : IsRiemannian I g
  complete : metric.LengthComplete
  k : BilinearField I M
  regular : Atlas.SmoothEntries Initial.basis k
  symmetric : ∀ p : M, ∀ v w, k p v w = k p w v
  constraints : Initial.Constraints metric k

namespace MaximalData

attribute [instance] topology charts smooth hausdorff countable connected

variable (D : MaximalData.{u})

instance : MeasurableSpace D.M := borel D.M
instance : BorelSpace D.M := ⟨rfl⟩

theorem k_regular : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField D.k) univ :=
  (Tensor.regularOn_ofFormField_iff _).mpr D.regular

theorem maximal (p : D.M) : Initial.trace D.metric D.k p = 0 := (D.constraints p).1

theorem vacuum : Initial.VacuumConstraints D.metric D.k :=
  ((Initial.constraints_iff D.metric D.k).mp D.constraints).2

theorem nonempty : Nonempty D.M := inferInstance

theorem distance_finite (p q : D.M) : D.metric.edist p q ≠ ⊤ := D.metric.finite_edist p q

theorem length_complete :
    letI : EMetricSpace D.M := D.metric.emetric
    CompleteSpace D.M := D.metric.length_complete D.complete

end MaximalData

end Curvature
