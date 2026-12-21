import Curvature.Extension.Reference.Divergence

/-!
# Cartesian constraints on the input neighbourhood

In Definition 43.1 (`st:annulus:setting`), the initial fields need only
be regular on the open set containing the closed unit ball. Identify
the two Christoffel formulas there before differentiating them.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology

namespace Curvature.Initial.Annulus

open Extension.Classical (X Spatial Matrix3 metricTrace normKsq christoffel divergence scalarCurvature)
open Extension.Radial (partial₁)
open RicciCoordinates (Γ part axis)


variable {U : Set X} {g k : X → Matrix3} {x : X}

theorem gamma (p : Einstein.ConstraintFields.Patch U g k) (a i j : Spatial) :
    EqOn (christoffel partial₁ g a i j) (Γ g a i j) U := by
  intro y hy
  have hd := (p.smooth_metric.contDiffAt (p.openSet.mem_nhds hy)).differentiableAt (by simp)
  have he (r s t : Spatial) : partial₁ r (fun z => g z s t) y =
      RicciCoordinates.grad g y r s t := RicciCoordinates.part_coord hd _ _ _
  simp only [christoffel,Γ,RicciCoordinates.G,RicciCoordinates.L,he]

theorem scalar (p : Einstein.ConstraintFields.Patch U g k) (hx : x ∈ U) :
    Chart.scalarCurvature (RicciCoordinates.field g) x = scalarCurvature partial₁ g x := by
  have hc (a i j : Spatial) : christoffel partial₁ g a i j x = Γ g a i j x :=
    gamma p a i j hx
  have hd (r a i j : Spatial) :
      partial₁ r (christoffel partial₁ g a i j) x = part r (Γ g a i j) x :=
    DFunLike.congr_fun ((gamma p a i j).eventuallyEq_of_mem (p.openSet.mem_nhds hx)).fderiv_eq
      (axis r)
  rw [← p.scalar_eq hx,Einstein.ConstraintFields.scalar,Einstein.ConstraintFields.trace,scalarCurvature,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (g x)⁻¹ j l = (g x)⁻¹ l j :=
    (Matrix.isHermitian_iff_isSymm.mp (p.positive _ hx).isHermitian).inv.apply l j
  simp only [hi,RicciCoordinates.ricci,Matrix.of_apply,hc,hd,Finset.sum_sub_distrib]
  ring

theorem div (p : Einstein.ConstraintFields.Patch U g k) (hx : x ∈ U) (j : Spatial) :
    (∑ i, ∑ l, (g x)⁻¹ i l * Chart.formD (RicciCoordinates.field g) (RicciCoordinates.field k)
      x (axis i) (axis l) (axis j)) = Extension.Classical.divergence partial₁ g k x j := by
  have hc (a i l : Spatial) : christoffel partial₁ g a i l x = Γ g a i l x :=
    gamma p a i l hx
  rw [← p.divergence_eq hx]
  simp only [Einstein.ConstraintFields.divergence,Einstein.ConstraintFields.covariant,Extension.Classical.divergence,
    WithLp.ofLp_toLp,hc,Finset.sum_add_distrib,sub_sub]
  rfl

theorem contractions (p : Einstein.ConstraintFields.Patch U g k) (hx : x ∈ U) :
    Chart.metricTrace (RicciCoordinates.field g) (RicciCoordinates.field k) x = metricTrace g k x ∧
    Einstein.ConstraintFields.normSq g k x = normKsq g k x := by
  refine ⟨(p.trace_eq hx).symm,?_⟩
  rw [Einstein.ConstraintFields.normSq,normKsq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Curvature.Initial.Annulus
