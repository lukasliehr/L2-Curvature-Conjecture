import Curvature.Initial.Double
import Curvature.Geometry.DifferentialBianchi.Trace

/-!
# Differentiating the two-form contractions in the rows

For `st:fd084-1:scalar-rows`. The metric only needs its given
finite regularity. Differentiating the raised endomorphism adds
a commutator with zero trace. The three covariant derivative slots
are expanded in their given order, without any symmetry of T.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Metric
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Chart (formD traceL)

variable (M : Metric) {T : Ambient → Chart.Form Ambient} {V W : Ambient → Ambient}
    {x : Ambient}

theorem form_deriv (hT : DifferentiableAt ℝ T x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (u : Ambient) :
    fderiv ℝ (fun y => T y (V y) (W y)) x u =
      formD M.dot T x u (V x) (W x) + T x (M.nabla V x u) (W x) +
        T x (V x) (M.nabla W x u) := by
  have hd := (hT.hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt
  rw [hd.fderiv,Chart.formD_apply hT,nabla_apply,nabla_apply]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    map_add,Γ]
  abel

theorem trace_deriv (hx : x ∈ M.Ω) (hT : DifferentiableAt ℝ T x) (u : Ambient) :
    fderiv ℝ (fun y => M.trace y (T y)) x u =
      ∑ i, ∑ j, (M.g x)⁻¹ i j * formD M.dot T x u (axis i) (axis j) := by
  let S := fun y => M.raise y (T y)
  let A := M.Γ x u
  let L := fderiv ℝ S x u + A.comp (S x) - (S x).comp A
  have hs : DifferentiableAt ℝ S x :=
    ((M.inverse_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_comp hT
  have he (y) (hy : y ∈ M.Ω) (v w : Ambient) : M.dot y (S y v) w = T y v w :=
    M.musical hy _ v w
  have hL (v w : Ambient) : M.dot x (L v) w = formD M.dot T x u v w := by
    have hl := Chart.hasFDerivAt_eval ((M.dot_diff hx).hasFDerivAt.clm_apply
      (Chart.hasFDerivAt_eval hs.hasFDerivAt v)) w
    have hr := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hT.hasFDerivAt v) w
    have hd : M.dot x (fderiv ℝ S x u v) w + fderiv ℝ M.dot x u (S x v) w =
        fderiv ℝ T x u v w :=
      DFunLike.congr_fun (Chart.hasFDerivAt_unique_on (M.open_set.uniqueDiffOn _ hx) hx hl hr
        (fun y hy => he y hy v w)) u
    rw [M.compatible hx,he _ hx] at hd
    change M.dot x (fderiv ℝ S x u v + M.Γ x u (S x v) - S x (M.Γ x u v)) w = _
    rw [Chart.formD_apply hT,map_sub,map_add,sub_apply,add_apply,he _ hx,← hd]
    unfold Γ
    abel
  have ht : fderiv ℝ (fun y => M.trace y (T y)) x u = traceL L := by
    have hc : traceL (A.comp (S x)) = traceL ((S x).comp A) :=
      LinearMap.trace_mul_comm ℝ A.toLinearMap (S x).toLinearMap
    refine (DFunLike.congr_fun
      ((traceL (E := Ambient)).hasFDerivAt.comp x hs.hasFDerivAt).fderiv u).trans ?_
    change traceL (fderiv ℝ S x u) = _
    unfold L
    rw [map_sub,map_add,hc,add_sub_cancel_right]
  rw [ht,Chart.traceL_eq_sum L (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.inverse_entries hx (L (axis i))]
  simp only [hL]

private theorem expand {n : ℕ} (A : Ambient [×n+1]→L[ℝ] ℝ) (u : Ambient) (v : Fin n → Ambient) :
    A.curryLeft u v = ∑ i, u i * A.curryLeft (axis i) v := by
  let L := (ContinuousMultilinearMap.apply ℝ _ ℝ v).comp A.curryLeft
  change L u = ∑ i, u i * L (axis i)
  simpa only [map_sum,map_smul,smul_eq_mul,RicciCoordinates.axis,Sobolev.axis] using (congrArg L (Sobolev.sum_coord_axis u)).symm

theorem formD_axes (T : Ambient → Chart.Form Ambient) (x u v w : Ambient) :
    formD M.dot T x u v w =
      ∑ i, ∑ j, ∑ k, u i * v j * w k * formD M.dot T x (axis i) (axis j) (axis k) := by
  let A := Chart.covDeriv M.Γ (Chart.covTwo (E := Ambient) ∘ T) x
  change A.curryLeft u ![v,w] = _
  rw [expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  change u i * (A.curryLeft (axis i)).curryLeft v ![w] = _
  rw [expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let B := (A.curryLeft (axis i)).curryLeft (axis j)
  change u i * (v j * B.curryLeft w ![]) = _
  rw [expand,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc,← mul_assoc]; rfl

end Curvature.Initial.Double.Metric
