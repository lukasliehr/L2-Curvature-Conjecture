import Curvature.Initial.HorizontalDerivatives.Connection
import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Algebra

/-!
# Divergence of a tangent vector in the global leaf chart

Contract with the orthonormalized graph columns. The trace is
unchanged when written as the coordinate trace of the raised
bilinear form. The divergence identity supplies the density.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

open Chart (traceL)
local notation "eb" => (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "R" => (F.rho g w s)

include h

theorem density_eq (y : Plane) :
    metricDensity eb (field γ y) = R y := by
  rw [metricDensity_of_positive _ ((leaf_metric h).symm y (mem_univ y)) (fun v hv =>
    Parabolic.Graph.form_positive (gamma_pos h y) hv)]
  exact congrArg (fun A : Mat 2 => √A.det) (RicciCoordinates.gram_form (γ y))

theorem plane_trace (y : Plane) (L : Plane →L[ℝ] Plane) :
    let E := euclideanOperator (Phase.orthogonalizer (γ y))
    ∑ i, field γ y (L (E (axis i))) (E (axis i)) = traceL L := by
  have ht := (leaf_metric h).metricTrace_eq_sum (mem_univ y) (RicciCoordinates.basis 2)
    (fun z => (field γ z).comp L)
  rw [Chart.metricTrace,← ContinuousLinearMap.comp_assoc,
    ((leaf_metric h).invertible y (mem_univ y)).inverse_comp_self,
    ContinuousLinearMap.id_comp] at ht
  simp only [RicciCoordinates.basis_apply,field,RicciCoordinates.gram_form,
    ContinuousLinearMap.comp_apply] at ht
  exact (ForcedStrip.VectorTrace.plane_trace (gamma_pos h y) ((field γ y).comp L)).trans ht.symm

theorem divergence_trace {V : Ambient → Ambient} {Y : Plane → Plane}
    (hv : Smooth F w s V) (hy : ContDiff ℝ (∞:ℕ∞ω) Y)
    (he : ∀ t, V (φX t) = P t (Y t)) (y : Plane) :
    F.divP g w V (φX y) = traceL (fderiv ℝ Y y + Γ₀ y (Y y)) := by
  let E := euclideanOperator (Phase.orthogonalizer (γ y))
  have hz : (s,y) ∈ box 2 := ⟨h.time,trivial⟩
  have hi (i : Fin 2) : F.leafFrame g w (φX y) i = P y (E (axis i)) := by
    simp only [Phase.leafFrame,F.u_X w hz,F.foot_X]
    rfl
  rw [Phase.divP,← plane_trace h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hi]
  refine (covariant h hv hy he y (E (axis i)) (E (axis i))).trans ?_
  rw [(leaf_metric h).christoffel_symm (mem_univ _) (E (axis i)) (Y y)]
  rfl

theorem divergence_formula {V : Ambient → Ambient} {Y : Plane → Plane}
    (hv : Smooth F w s V) (hy : ContDiff ℝ (∞:ℕ∞ω) Y)
    (he : ∀ t, V (φX t) = P t (Y t)) (y : Plane) :
    F.divP g w V (φX y) =
      (R y)⁻¹ * ∑ i, fderiv ℝ (fun z => R z * Y z i) y (axis i) := by
  let B := fun z => R z • Y z
  have hd : DifferentiableAt ℝ B y :=
    (h.weight.1.differentiable (by simp) y).smul (hy.differentiable (by simp) y)
  have hc := (leaf_metric h).divergence_density (mem_univ y) eb (hy.differentiable (by simp) y)
  simp_rw [density_eq h] at hc
  rw [divergence_trace h hv hy he,← div_eq_inv_mul,eq_div_iff
    (by linarith [(h.density y).1] : R y ≠ 0),hc,
    Chart.traceL_eq_sum _ (RicciCoordinates.basis 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply]
  exact DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
    hd.hasFDerivAt).fderiv.symm) (axis i)

end Curvature.Initial.HorizontalDerivatives
