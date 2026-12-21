import Curvature.Weighted.Elliptic.Forward.Bound

/-!
# The scalar operator at the central weight

Theorem 16.25(1). The actual map is defined on the completed
partition spaces. It agrees with the local weak expression for
every representative. The bound is uniform before choosing a
metric and potential with the specified sizes.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V : M → ℝ} (hV : A.Potential V)

theorem zero_potential : A.Potential 0 := by
  refine ⟨contMDiff_const,fun _ => le_rfl,?_⟩
  simp only [Pi.zero_apply,mul_zero]
  exact MemLp.zero

include hV in
theorem realize_J (x : A.Space 2 (-1/2)) :
    ∃ y : A.Space 0 (-5/2), A.repr y =ᵐ[A.μ] operator hg V (A.repr x) :=
  (A.exists_repr hg (by decide : 0 ≤ 2)).mp (A.forward hV (A.mem_repr le_rfl x)).1

def linearJ : A.Space 2 (-1/2) →ₗ[ℝ] A.Space 0 (-5/2) where
  toFun x := (A.realize_J hV x).choose
  map_add' x y := by
    have hu := (A.mem_repr le_rfl x).1
    have hv := (A.mem_repr le_rfl y).1
    refine A.space_ext ((A.realize_J hV (x+y)).choose_spec.trans ?_)
    refine (operator_congr hg (A.source_local hV.weighted).1
      (A.mem_repr le_rfl (x+y)).1 EventuallyEq.rfl (A.repr_add hg x y)).trans ?_
    exact (operator_add hg V hu hv).trans (((A.realize_J hV x).choose_spec.add
      (A.realize_J hV y).choose_spec).symm.trans (A.repr_add hg _ _).symm)
  map_smul' t x := by
    refine A.space_ext ((A.realize_J hV (t • x)).choose_spec.trans ?_)
    refine (operator_congr hg (A.source_local hV.weighted).1
      (A.mem_repr le_rfl (t • x)).1 EventuallyEq.rfl (A.repr_smul hg t x)).trans ?_
    exact (operator_smul hg V (A.mem_repr le_rfl x).1 t).trans
      (((A.realize_J hV x).choose_spec.const_smul t).symm.trans (A.repr_smul hg t _).symm)

theorem linearJ_bound (x : A.Space 2 (-1/2)) :
    ‖A.linearJ hV x‖ ≤
      (A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ)).toReal * ‖x‖ := by
  have he := (A.forward hV (A.mem_repr le_rfl x)).2
  rw [← A.norm_eq_of_ae hg (A.linearJ hV x) (A.realize_J hV x).choose_spec,
    ← A.norm_eq x] at he
  have hc := A.forwardCost_finite A.Λ A.Qg_finite A.Gc_finite hV.weighted.2
  simpa only [ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne enorm_lt_top.ne) he

def J : A.Space 2 (-1/2) →L[ℝ] A.Space 0 (-5/2) :=
  (A.linearJ hV).mkContinuous
    (A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ)).toReal
    (A.linearJ_bound hV)

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
theorem J_norm : ‖A.J hV‖ₑ ≤
    A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ) := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ((A.J hV).opNorm_le_bound ENNReal.toReal_nonneg
    (A.linearJ_bound hV))).trans ENNReal.ofReal_toReal_le

theorem J_repr (x : A.Space 2 (-1/2)) :
    A.repr (A.J hV x) =ᵐ[A.μ] operator hg V (A.repr x) :=
  (A.realize_J hV x).choose_spec

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
theorem J_zero_norm : ‖A.J A.zero_potential‖ₑ ≤ A.forwardCost A.Λ A.Qg A.Gc 0 := by
  simpa using A.J_norm A.zero_potential

theorem J_repr_of_ae (x : A.Space 2 (-1/2)) {u : M → ℝ} (hu : A.repr x =ᵐ[A.μ] u) :
    A.repr (A.J hV x) =ᵐ[A.μ] operator hg V u :=
  (A.J_repr hV x).trans (operator_congr hg (A.source_local hV.weighted).1
    (A.mem_repr le_rfl x).1 EventuallyEq.rfl hu)

end AtlasData
end Curvature.Weighted.Elliptic
