import Curvature.Initial.Cap.Outer.Round

/-!
# Identification with the regular phase geometry

Lemma `st:fd096-3:outer-integrals`. The finite-dimensional formulas
for each row are evaluated on the very same covector, metric and
second form. Recover the ambient covariant Hessian through the
Christoffel symbols and the negative metric trace in Cartesian axes.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field form_inner)
open Sobolev (directional classicalGradient axis sum_coord_axis)
open Angular (Sphere)
open RicciCoordinates (Mat form)
open Inversion (Seed)
open Bounds (Regular)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def projected (P : X →L[ℝ] X) (T : Chart.Form X) : Chart.Form X :=
  (((T.comp P).flip).comp P).flip

theorem form_entries (T : Chart.Form X) (v e : X) :
    T v e = ∑ i, ∑ j, T (axis i) (axis j) * (v i * e j) := by
  conv_lhs => rw [← sum_coord_axis v,← sum_coord_axis e]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_entries (M : Double.Metric) {x : X} (hx : x ∈ M.Ω) (T : Chart.Form X) :
    M.trace x T = ∑ i, ∑ j, (M.g x)⁻¹ i j * T (axis i) (axis j) := by
  rw [Double.Metric.trace,Chart.traceL_eq_sum _ (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.inverse_entries hx (M.raise x T (RicciCoordinates.axis i))]
  simp only [M.musical hx]
  rfl

variable {G k : Field} {u : Seed} {D η : ℝ} (h : Phase D η u)

namespace Phase
include h

theorem regular (hg : ContDiff ℝ ∞ G) (hp : ∀ x, G x ∈ admissible) :
    Regular G u := by
  refine ⟨⟨hg,fun _ => admissible_pos (hp _)⟩,h.smooth,?_⟩
  intro x w he
  have hh := h.close x w
  have hz : classicalGradient (fun y => u (y,w)) x = 0 := by
    apply PiLp.ext
    intro i
    change Optical.Dx u w x (axis i) = 0
    rw [he,zero_apply]
  rw [hz,zero_sub,norm_neg,norm_eq_of_mem_sphere] at hh
  norm_num at hh

variable (q : Regular G u) (k : Field) (x : X) (w : Sphere)
local notation "Z" => state G k u (x,w.val)
local notation "gradU" => q.cartesian.grad (fun y => u (y,w)) x

theorem raise : euclideanOperator (G x)⁻¹ (State.p Z) = gradU := by
  rw [h.covector]
  apply PiLp.ext
  intro i
  exact (q.cartesian.gradient_components (mem_univ x) (fun y => u (y,w)) i).symm

theorem a_eq : State.a Z = q.a w x := by
  change (√(form (G x)⁻¹ (State.p Z) (State.p Z)))⁻¹ =
    (√(form (G x) gradU gradU))⁻¹
  rw [form_inner,h.raise q]
  have he : form (G x) gradU gradU = fderiv ℝ (fun y => u (y,w)) x gradU :=
    q.cartesian.gradient_pair (mem_univ x) _ _
  have hh (f : X → ℝ) (v : X) : fderiv ℝ f x v = ⟪classicalGradient f x,v⟫ := by
    conv_lhs => rw [← sum_coord_axis v]
    conv_rhs => rw [← sum_coord_axis v]
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by
      simp [classicalGradient,axis,EuclideanSpace.inner_single_right]
  rw [he,h.covector,hh]

theorem Y_eq : State.Y Z = q.N w x := by
  change State.a Z • euclideanOperator (G x)⁻¹ (State.p Z) = _
  rw [h.a_eq q,h.raise q]
  rfl

theorem P_eq (v : X) : State.P Z v = q.project w x v := by
  rw [State.P,h.Y_eq q]
  rfl

theorem Hess_eq (i j : I) :
    State.Hess Z i j = q.cartesian.hess (fun y => u (y,w)) x (axis i) (axis j) := by
  have hs := (q.spatial w).contDiffAt (x := x)
  have he := q.cartesian.hessian_apply (W := fun _ => axis j)
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (differentiableAt_const _) (axis i)
  rw [Double.Metric.nabla_apply,fderiv_const_apply,zero_apply,zero_add] at he
  rw [State.Hess,h.hessian,he,h.covector]
  refine congrArg (fun z => directional [axis i,axis j] (fun y => u (y,w)) x - z) ?_
  conv_rhs => rw [← sum_coord_axis (q.cartesian.Γ x (axis i) (axis j))]
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (· * fderiv ℝ (fun y => u (y,w)) x (axis r))
    (q.cartesian.components (mem_univ x) i j r).symm

theorem theta_eq (i j : I) :
    field (actual G k u) w (theta i j) x = q.a w x *
      q.cartesian.hess (fun y => u (y,w)) x (q.project w x (axis i)) (q.project w x (axis j)) := by
  change State.theta Z i j = _
  rw [State.theta,h.a_eq q,form_entries]
  simp_rw [h.Hess_eq q,h.P_eq q]

theorem trace_eq :
    field (actual G k u) w trace x =
      -q.cartesian.trace x (projected (q.project w x)
        (q.a w x • q.cartesian.hess (fun y => u (y,w)) x + form (k x))) := by
  rw [trace_entries q.cartesian (mem_univ x)]
  change State.t Z = _
  rw [State.t]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [h.P_eq q,h.P_eq q]
  have ht := h.theta_eq q k x w i j
  change State.theta Z i j = _ at ht
  rw [ht]
  simp only [projected,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    smul_apply,smul_eq_mul]
  rfl

end Phase
end Curvature.Initial.Cap.Outer
