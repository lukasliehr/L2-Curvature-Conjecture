import Curvature.Optical.CutTrace.Transfer.Chart

/-!
# Tangent isometry and the positive section basis

For `st:a16-null-curvature:trace`, the differential on the cut sends
the parameter columns to precisely the tangent vectors on which the
signed identities were proved. The imposed spacetime orientation fixes
the area sign of this transported frame.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutTrace.Transfer

open Sharp (X)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "S" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,X)
local notation "C" => H.d.cutLevel ht

@[implicit_reducible] def charts : ChartedSpace X (Leaf H ht) := ((C).embedded H.u₀).charted
attribute [local instance] charts

theorem manifold : IsManifold R ∞ (Leaf H ht) := ((C).embedded H.u₀).manifold
attribute [local instance] manifold CutLevel.finite

def push (x : X) : X ≃ₗ[ℝ] (C).tangent (point H ht x) :=
  IsometricPullback.tangent (diffeo H ht) x

theorem column (x v : X) :
    (C).inclusion (point H ht x) (push H ht x v) = H.Z (t,x) v := by
  have hh := mfderiv_comp_apply x
    (((C).embedded H.u₀).inclusion_smooth.mdifferentiable (by simp) (diffeo H ht x))
    ((diffeo H ht).mdifferentiable (by simp) x) v
  exact hh.symm

theorem metric (x u v : X) :
    (C).γ H.u₀ (point H ht x) (push H ht x u) (push H ht x v) = H.γ (t,x) u v := by
  rw [CutLevel.γ_apply,column,column]
  rfl

theorem induced :
    inducedField R R (diffeo H ht) ((C).γ H.u₀) = (fun y => H.γ (t,y)) := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact metric H ht x u v

def frame (x : X) : Basis (Fin 2) ℝ ((C).tangent (point H ht x)) :=
  (H.e t x).map (push H ht x)

theorem frame_apply (x : X) (i : Pair) : frame H ht x i = push H ht x (H.e t x i) :=
  Basis.map_apply _ _ _

theorem ortho (x : X) :
    Observer.OrthoFrame ((C).γ H.u₀ (point H ht x)).toBilinForm (frame H ht x) := by
  intro i j
  rw [frame_apply,frame_apply,ContinuousLinearMap.toBilinForm_apply,metric]
  exact H.parallel.ortho _ ht x i j

theorem positive (x : X) : (H.cut ht).PositiveFrame (point H ht x) (frame H ht x) := by
  refine ⟨ortho H ht x,?_⟩
  rw [ClosedData.Cut.ε_apply,frame_apply,frame_apply,column,column]
  exact H.oriented (t,x) (ClosedData.mem ht)

theorem lift_push (x v : X) :
    ((H.d.cutLift ht (point H ht x)).e (push H ht x v)).val =
      (H.lift (z := (t,x)) (ClosedData.mem ht) v).val := by
  rw [ClosedData.cutLift_apply,column,Hodge.Geometry.lift_apply]
  rfl

end Curvature.Optical.CutTrace.Transfer
