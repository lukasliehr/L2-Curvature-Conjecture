import Curvature.Registration.Graph.Differential
import Curvature.Registration.MatchedData.Reference

/-!
# Spatial labels of a reference fibre

Definition 32.15 (`st:fm034-2:matched-data`). The reference chart is
relative to the signed time side. Its inverse, restricted to a fixed
real time, takes values in the given full leaf.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

theorem spaceProjection_apply (y : Target) : spaceProjection y = Einstein.spacePart y := rfl

theorem point_smooth (a : ℝ) : ContDiff ℝ ∞ (Einstein.point a) :=
  Einstein.spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)

namespace CapReference
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

include R in
theorem leaf_nonempty (a : J) : Nonempty (Leaf J τ a) := by
  obtain ⟨x,hx⟩ := (show a.val ∈ range τ by rw [R.onto]; exact a.property)
  exact ⟨⟨x,hx⟩⟩

def atTime (a : J) (x : X) : Leaf J τ a :=
  letI := R.leaf_nonempty a
  Function.invFun (inclusion J τ a) (R.y.invFun (Einstein.point a.val x))

theorem atTime_apply (a : J) {x : X} (hx : Einstein.point a.val x ∈ R.y.target) :
    (R.atTime a x).val = R.y.invFun (Einstein.point a.val x) := by
  letI := R.leaf_nonempty a
  exact Function.invFun_eq (f := inclusion J τ a)
    ⟨⟨_,(R.inverse_time hx).trans (Einstein.point_time _ _)⟩,rfl⟩

theorem atTime_continuous (a : J) {A : Set X} (ha : MapsTo (Einstein.point a.val) A R.y.target) :
    ContinuousOn (R.atTime a) A := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_induced_rng.mpr
  change Continuous (A.restrict (fun x => (R.atTime a x).val))
  apply continuousOn_iff_continuous_restrict.mp
  exact (R.inverse_smooth.continuousOn.comp (point_smooth _).continuous.continuousOn ha).congr
    fun _ hx => R.atTime_apply a (ha hx)

include R in
theorem immersion (a : J) (x : Leaf J τ a) : Function.Injective (mfderiv S I (inclusion J τ a) x) := by
  intro u v he
  by_contra hn
  have H := (R.spatial a).positive x _ (sub_ne_zero.mpr hn)
  rw [inducedField_apply,map_sub,he,sub_self,map_zero] at H
  exact lt_irrefl _ H

end CapReference
end Curvature.Registration
