import Curvature.Heat.Setting.Induced.Probe
import Curvature.Heat.Setting.Induced.Tensor
import Curvature.Heat.Setting.Induced.Metric

/-!
# The induced metric connection in arbitrary tangent directions

Definition `st:heat-b:setting` (5). Contract the new derivative slot
against a real tangent vector. Metric compatibility uses precisely
the Hermitian form in the Hilbert space of bundle-valued covectors.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {z w : B.Form} {s : B.Section} {U : Set X}

def inducedAlong (z : B.Form) (x v : X) (j : Fin 2) : B.Fibre x :=
  ∑ i, (v i : ℂ) • B.induced P z x i j

theorem inducedAlong_axis (z : B.Form) (x : X) (i j : Fin 2) :
    B.inducedAlong P z x (axis i) j = B.induced P z x i j := by
  simp [inducedAlong,axis,ite_smul]

theorem inducedAlong_smooth (ho : IsOpen U)
    (hz : ∀ k, B.SmoothOn (fun y => z y k) U)
    {v : X → X} (hv : ContDiffOn ℝ ∞ v U) (j : Fin 2) :
    B.SmoothOn (fun x => B.inducedAlong P z x (v x) j) U := by
  have hh (i : Fin 2) := B.smooth_weight ((contDiffOn_piLp 2).mp hv i)
    (B.induced_smooth_on P ho hz i j)
  simp only [inducedAlong,Fin.sum_univ_two]
  exact (hh 0).add (hh 1)

theorem inducedAlong_weight_on (ho : IsOpen U) {x : X} (hx : x ∈ U)
    {a : X → Fin 2 → ℝ} (ha : ∀ j, ContDiffOn ℝ ∞ (fun y => a y j) U)
    (hs : B.SmoothOn s U) (v : X) (j : Fin 2) :
    B.inducedAlong P (fun y k => (a y k : ℂ) • s y) x v j =
      ((∑ i, v i * P.cotangent a x i j : ℝ) : ℂ) • s x +
      (a x j : ℂ) • B.along s x v := by
  simp only [inducedAlong,B.induced_weight_on P ho hx ha hs,B.along_components s x v,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,Finset.smul_sum,smul_add,
    Finset.sum_add_distrib,mul_smul,smul_comm (a x j : ℂ)]

theorem inducedAlong_metric_on (ho : IsOpen U) {x : X} (hx : x ∈ U)
    (hz : ∀ j, B.SmoothOn (fun y => z y j) U)
    (hw : ∀ j, B.SmoothOn (fun y => w y j) U) (v : X) :
    fderiv ℝ (fun y => P.formPair y (z y) (w y)) x v =
      P.formPair x (B.inducedAlong P z x v) (w x) +
        P.formPair x (z x) (B.inducedAlong P w x v) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  simp only [map_smul,B.induced_metric_on P ho hx hz hw]
  simp only [Comparable.formPair,inducedAlong,Fin.sum_univ_two,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← Complex.coe_smul,smul_eq_mul]
  ring

end Curvature.Heat.Plane.BundleData
