import Curvature.Optical.Bootstrap.Scalar.Acceleration.Lists
import Curvature.Optical.Bootstrap.Resolvent.Optical.Trace
import Curvature.Optical.Potential

/-!
# Components of the acceleration primitive and error

In `st:fd112-2:scalar` the matrix product has the outgoing
second form on the left. Collect its two terms with the same
weights as the differentiated second forms in the primitive.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open Potential (parallelFrame)
open Massive.Correction.Bilinear (second_list)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

local notation "f" => parallelFrame A.broad

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

theorem kappa_entry (z : PlaneEvent) (i : Fin 2) :
    A.setting.list A.setting.kappaBar z ![i] = (f).F i z := by
  rw [Hodge.Setting.list,Defect.one]
  rfl

theorem chi_entry (z : PlaneEvent) (i j : Fin 2) :
    A.setting.list A.setting.χ z ![i,j] = (f).B i j z :=
  second_list A.setting A.setting.χ z i j

theorem base_entry (z : PlaneEvent) (i j : Fin 2) :
    base A z ![i,j] = (f).K i j z + 1/2 * (f).B i j z := by
  rw [base,Pi.add_apply,PiLp.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,
    chi_entry,second_list]
  rfl

theorem primitive_entry (w : PlaneEvent → X) (z : PlaneEvent) (i j : Fin 2) :
    primitive A w z i ![j] = (f).P w i j z := by
  rw [primitive,Function.comp_apply,pack_apply,Pi.sub_apply,PiLp.sub_apply,Pi.smul_apply,
    PiLp.smul_apply,smul_eq_mul,Function.comp_apply,rotation_apply,base_entry]
  rfl

theorem lapse_entry (z : PlaneEvent) (i j : Fin 2) :
    WeakRay.dnTensor A (A.setting.list A.setting.kappaBar) z i ![j] =
      (f).dn i z * (f).F j z := by
  rw [WeakRay.dnTensor,WeakRay.tensor_apply,PiLp.smul_apply,smul_eq_mul,kappa_entry,
    Hodge.Setting.list,Defect.one,BroadFace.Chart.dP_apply]
  rfl

private theorem regroup (a b k c d : ℝ) (u v w : Fin 2 → ℝ) :
    a * b + (∑ l, u l * (v l + 1/2*w l)) - d * (k + 1/2*c) =
      a * b + (∑ l, u l * v l) - d * (c+k) + 1/2 * (∑ l, u l * w l) + 1/2*d*c := by
  simp only [Fin.sum_univ_two]
  ring

theorem lower_entry (z : PlaneEvent) (i j : Fin 2) :
    WeakRay.dnTensor A (A.setting.list A.setting.kappaBar) z i ![j] +
      A.setting.n z * quadratic A z i ![j] = (f).lower i j z := by
  rw [lapse_entry,Potential.Frame.lower]
  refine congrArg ((f).dn i z * (f).F j z + ·) (congrArg (A.setting.n z * ·) ?_)
  simp only [quadratic,Pi.sub_apply,Pi.add_apply,PiLp.sub_apply,PiLp.add_apply,
    WeakRay.tensor_apply,PiLp.smul_apply,smul_eq_mul,multiply_apply,dilate_apply,
    kappa_entry,chi_entry,base_entry,Resolvent.scalar_entry]
  exact regroup _ _ _ _ (A.setting.defect z) (fun l => (f).B i l z)
    (fun l => (f).K l j z) (fun l => (f).B l j z)

theorem error_entry (e : PlaneEvent → X) (z : PlaneEvent) (i j : Fin 2) :
    error A e z i ![j] = (f).G e i j z := by
  rw [error,Pi.add_apply,Pi.sub_apply,Pi.smul_apply',Pi.smul_apply,Function.comp_apply,
    Function.comp_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,
    PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,pack_apply,rotation_apply,
    smul_eq_mul,smul_eq_mul,Potential.Frame.G,Potential.remainder,← lower_entry A]
  exact sub_add_eq_add_sub _ _ _

end Curvature.Optical.Bootstrap.Scalar
