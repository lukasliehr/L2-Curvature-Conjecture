import Curvature.Introduction.Maximal

/-!
# A second pair of forms on the very same labels

For `st:P0-match:causal:restart`, the two initial data need not be
equal. Fix the manifold, its topology and atlas when specifying the
other pair of forms and the proofs that they constitute maximal data.
-/

open Filter Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.MaximalData
open Harmonic (X)

universe u

local notation "I" => 𝓘(ℝ,X)
variable (D : MaximalData.{u})

structure Forms where
  g : BilinearField I D.M
  metric : IsRiemannian I g
  complete : metric.LengthComplete
  k : BilinearField I D.M
  regular : Atlas.SmoothEntries Initial.basis k
  symmetric : ∀ p : D.M, ∀ v w, k p v w = k p w v
  constraints : Initial.Constraints metric k

def Forms.data {D : MaximalData.{u}} (q : D.Forms) : MaximalData.{u} where
  M := D.M
  g := q.g
  metric := q.metric
  complete := q.complete
  k := q.k
  regular := q.regular
  symmetric := q.symmetric
  constraints := q.constraints

def forms : D.Forms :=
  ⟨D.g, D.metric, D.complete, D.k, D.regular, D.symmetric, D.constraints⟩

@[simp] theorem forms_data : D.forms.data = D := rfl

end Curvature.MaximalData
