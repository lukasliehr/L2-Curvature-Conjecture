import Curvature.Optical.Massive.Continuous.Strong
import Curvature.Optical.Massive.Continuous.Core
import Curvature.Optical.Massive.Continuous.Geometry
import Curvature.Optical.Massive.Slice.Negative.Basic

/-!
# The shifts, their inverses, and the gradients

The distributional equalities on the compact core identify the
Fourier outputs without choosing representatives of arbitrary
Sobolev vectors. This works at the pivot and at the half order.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.ContinuousInverse

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis)
open Sobolev.VectorDistribution
open Graph (Shifted Derivative Models physical)

variable {I W : Type*} [TopologicalSpace I]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C a b : ℝ} {D : Block W} {P : I → Small C₀ h η} {c : ℂ}
    (H : Coefficients P)

set_option maxHeartbeats 450000

include H

theorem shift (ha : a ≤ 0) (hb : 0 ≤ b) (S : ∀ t, Shifted D (P t) a b c) :
    Strong (fun t => (S t).e.toContinuousLinearMap) (3/2) := by
  refine Strong.of_dense (by norm_num) (fun t => (S t).forward)
    (Graph.physical_dense hb) ?_
  rintro z ⟨u,hu,hk,he⟩
  have hh : physical hb z = L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable :=
    L1Loc.ext ((Graph.physical_ae hb z).trans (he.trans (L1Loc.repr_ofFunction ℂ _).symm))
  refine compact ha (f := fun t => D.expr (P t).toPlane u) (H.expr D hu) hk
    (fun t _ => Coefficients.expr_zero D (P t)) (fun t => (S t).e z)
    (c • complexInjection b z) (fun t => ?_)
  rw [(S t).equation,hh,D.weakExpr_smooth _ hu]

theorem inverse (ha : a ≤ 0) (hb : 0 ≤ b) (S : ∀ t, Shifted D (P t) a b c) :
    Strong (fun t => (S t).e.symm.toContinuousLinearMap) 2 :=
  Strong.inverse (U := fun t => (S t).e) (shift H ha hb S) (by norm_num)
    (fun t => (S t).inverse)

theorem gradient (ha : a ≤ 0) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (G : ∀ t, Derivative D (P t) a b C) :
    Strong (fun t => (G t).out) (2*C) := by
  refine Strong.of_dense (by positivity)
    (fun t => (G t).out.opNorm_le_bound (by positivity) (G t).out_le)
    (Graph.physical_dense hb) ?_
  rintro z ⟨u,hu,hk,he⟩
  refine compact ha (f := fun t => D.grad (P t).toPlane u) (H.grad D hu) hk
    (fun t _ => Coefficients.grad_zero D (P t)) (fun t => (G t).out z)
    0 (fun t => ?_)
  rw [add_zero]
  exact (G t).out_smooth z hu he

theorem differentiated (ha : a ≤ 0) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (G : ∀ t, Derivative D (P t) a b C) (S : ∀ t, Shifted D (P t) a b c) :
    Strong (fun t => (G t).out.comp (S t).e.symm.toContinuousLinearMap) (4*C) := by
  rw [show 4*C = 2*C*2 by ring]
  exact (gradient H ha hb hC G).comp (inverse H ha hb S)

theorem R₀ (hC : 0 ≤ C) (M : ∀ t, Models D (P t) C) :
    Strong (fun t => (M t).R₀) (4*C) := by
  have hr := differentiated H le_rfl zero_le_one hC
    (fun t => (M t).gradient) (fun t => (M t).plus)
  refine ⟨hr.nonneg,fun t => (M t).R₀.opNorm_le_bound hr.nonneg (fun u => ?_),fun u => ?_⟩
  · rw [(M t).R₀_apply,LinearIsometryEquiv.norm_map]
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map] using hr.bound t ((Hs.zeroEquiv 2 W).symm u)
  · exact (Hs.zeroEquiv 2 (Gradient 2 W)).continuous.comp
      (hr.continuous ((Hs.zeroEquiv 2 W).symm u))

theorem Rhalf (hC : 0 ≤ C) (M : ∀ t, Models D (P t) C) :
    Strong (fun t => (M t).Rhalf) (4*C) :=
  differentiated H (by norm_num) (by norm_num) hC
    (fun t => (M t).halfGradient) (fun t => (M t).halfPlus)

end Curvature.Optical.Massive.ContinuousInverse
