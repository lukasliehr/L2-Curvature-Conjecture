import Curvature.Optical.Massive.Lists.ProjectionLemmas

/-!
# Fixed spaces of continuous projections

The closed subspace and both restricted maps use the ambient
norm and the original value inclusion.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
noncomputable section

namespace Curvature.Optical.Massive.Sums

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (Q : (PiLp 2 H) →L[ℝ] (PiLp 2 H)) (i : (PiLp 2 H) →L[ℝ] Y) (P : Submodule ℝ Y)

def fixed : Submodule ℝ (PiLp 2 H) := (Q - ContinuousLinearMap.id ℝ (PiLp 2 H)).ker

theorem fixed_iff (v : (PiLp 2 H)) : v ∈ fixed Q ↔ Q v = v := sub_eq_zero

theorem fixed_closed : IsClosed (fixed Q : Set (PiLp 2 H)) :=
  (Q - ContinuousLinearMap.id ℝ (PiLp 2 H)).isClosed_ker

def proj (he : ∀ v, Q (Q v) = Q v) : (PiLp 2 H) →L[ℝ] fixed Q :=
  Q.codRestrict _ fun v => (fixed_iff Q _).mpr (he v)

theorem proj_id (he : ∀ v, Q (Q v) = Q v) (v : fixed Q) : proj Q he v.val = v :=
  Subtype.ext ((fixed_iff Q _).mp v.property)

def incl (h : ∀ v, v ∈ fixed Q ↔ i v ∈ P) : fixed Q →L[ℝ] P :=
  (i.comp (fixed Q).subtypeL).codRestrict _ fun u => (h _).mp u.property

theorem incl_injective (h : ∀ v, v ∈ fixed Q ↔ i v ∈ P)
    (hi : Function.Injective i) : Function.Injective (incl Q i P h) :=
  fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

end Curvature.Optical.Massive.Sums
