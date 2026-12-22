import Curvature.Optical.Transported.Metric
import Curvature.Geometry.RicciFrames

/-!
# Vector and covector slots in the transported basis

For `st:fm113-1:transported-connection` compute the coefficients of the
raised null form in the coordinate basis. The tensor derivative in the
one-form slot has the minus sign from the projected dual rule.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open Sharp.Frame (basis SlabField)
open Tensor (oneFormEquiv)
open Chart (gram)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M} {W : Set (ℝ × X)} {x : ℝ × X → M}
    {u : ℝ} (P : Transported d W x u) {z : ℝ × X}

def G (z : ℝ × X) := (gram (P.γ z) basis)⁻¹

theorem A_component (hz : z ∈ P.domain) (i j : Fin 2) :
    basis.repr (P.A z (basis i)) j =
      ∑ k, bilinear (P.K z) (basis i) (basis k) * P.G z k j := by
  have h : Chart.IsMetricOn (fun _ : X => P.γ z) univ :=
    ⟨isOpen_univ,contDiffOn_const,fun _ _ => P.γ_symm hz,fun _ _ => P.γ_invertible hz⟩
  rw [h.coord_inverse_gram (mem_univ 0) basis]
  exact Finset.sum_congr rfl fun k _ => by
    rw [P.A_apply hz,h.inverse_gram_symm (mem_univ 0) basis j k,mul_comm]
    rfl

theorem A_expansion (hz : z ∈ P.domain) (i : Fin 2) :
    P.A z (basis i) =
      ∑ j, (∑ k, bilinear (P.K z) (basis i) (basis k) * P.G z k j) • basis j := by
  simpa only [P.A_component hz] using (basis.sum_repr (P.A z (basis i))).symm

theorem Dt_dual (p : SlabField 0 1) (z : ℝ × X) (i : Fin 2) :
    oneFormEquiv X (P.Dt p z) (basis i) =
      derivWithin (fun t => oneFormEquiv X (p (t,z.2)) (basis i)) (Icc a c) z.1 -
      oneFormEquiv X (p z) (P.A z (basis i)) := by
  rw [← Tensor.oneForm_component basis _ Fin.elim0 (fun _ => i),Dt,
    SectionCurl.Dt,LinearEquiv.apply_symm_apply,Tensor.covar_apply]
  simp only [Matrix.of_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,
    Fin.sum_univ_one,Tensor.frameMatrix_apply,Sharp.Frame.Spatial.array,
    Tensor.oneForm_component,Function.update_self]
  congr 1
  conv_rhs => rw [← basis.sum_repr (P.A z (basis i))]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

theorem Dt_covector (hz : z ∈ P.domain) (p : SlabField 0 1) (i : Fin 2) :
    oneFormEquiv X (P.Dt p z) (basis i) =
      derivWithin (fun t => oneFormEquiv X (p (t,z.2)) (basis i)) (Icc a c) z.1 -
      ∑ k, ∑ j, bilinear (P.K z) (basis i) (basis k) * P.G z k j *
        oneFormEquiv X (p z) (basis j) := by
  rw [P.Dt_dual,P.A_expansion hz]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
  exact congrArg (_ - ·) Finset.sum_comm

end Curvature.Optical.Transported
