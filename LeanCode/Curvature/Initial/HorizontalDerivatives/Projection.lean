import Curvature.Initial.HorizontalDerivatives.Basic
import Curvature.Initial.StripParabolic.Divergence

/-!
# Contravariant gradient in the leaf coordinates

Duality against the graph columns determines the vector in
the kernel of du. The inverse Gram matrix computes its two
horizontal components.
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

include h

theorem leaf_metric : Chart.IsMetricOn (field γ) univ :=
  EntireGraph.induced_metric (F.orthogonal w) h.metric (F.slice w h.time) h.smooth

theorem gamma_pos (y : Plane) : (γ y).PosDef :=
  EntireGraph.induced_pos (F.orthogonal w) h.metric _ y

theorem ambient_metric : Chart.IsMetricOn (field g) univ :=
  ⟨isOpen_univ,RicciCoordinates.field_regular h.smooth.contDiffOn,
    fun x _ => RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp (h.metric x).isHermitian),
    fun x _ => RicciCoordinates.form_invertible (h.metric x).det_pos.ne'⟩

theorem a_pos (y : Plane) : 0 < F.a g w (φX y) := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  apply Parabolic.Graph.form_positive (h.metric _)
  intro he
  have hh := ForcedStrip.S2.form_gradient h.metric w F (φX y)
  rw [he,map_zero] at hh
  exact h.regular _ (mem F w h.time y).1 hh.symm

theorem normal_unit (y : Plane) : form (g (φX y)) (F.N g w (φX y)) (F.N g w (φX y)) = 1 := by
  let V := F.gradient g w (φX y)
  have he : 0 < √(form (g (φX y)) V V) := inv_pos.mp (a_pos h y)
  rw [Phase.N,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    Phase.a,inv_pow,Real.sq_sqrt (Real.sqrt_pos.mp he).le,
    inv_mul_cancel₀ (Real.sqrt_pos.mp he).ne']

theorem project_tangent (y : Plane) (V : Ambient) :
    F.du w (φX y) (F.projection g w (φX y) V) = 0 := by
  have he := F.projected_unit h.metric w (φX y) V (normal_unit h y)
  rw [RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp (h.metric _).isHermitian),
    Phase.N,map_smul,smul_apply,smul_eq_mul,ForcedStrip.S2.form_gradient h.metric] at he
  exact (mul_eq_zero.mp he).resolve_left (a_pos h y).ne'

theorem project_push (y v : Plane) :
    F.projection g w (φX y) (F.push w s y v) = F.push w s y v := by
  rw [Phase.projection,Phase.N,
    RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp (h.metric _).isHermitian),
    map_smul,smul_apply,smul_eq_mul,ForcedStrip.S2.form_gradient h.metric,push_du h,
    mul_zero,zero_smul,sub_zero]

theorem dP_pair {φ : Ambient → ℝ} (hφ : Smooth F w s φ) (y v : Plane) :
    form (γ y) (F.foot w (F.dP g w φ (φX y))) v =
      fderiv ℝ (φ ∘ φX) y v := by
  rw [← F.push_pair w g h.time,Phase.dP,push_foot h y _ (project_tangent h y _),
    F.projection_adjoint h.metric,project_push h,F.scalar_musical h.metric]
  exact (pull_diff h.time hφ y v).symm

theorem foot_dP {φ : Ambient → ℝ} (hφ : Smooth F w s φ) (y : Plane) :
    F.foot w (F.dP g w φ (φX y)) = Chart.scalarGradient (field γ) (φ ∘ φX) y := by
  apply (RicciCoordinates.form_invertible (gamma_pos h y).det_pos.ne').injective
  apply ContinuousLinearMap.ext
  intro v
  exact (dP_pair h hφ y v).trans (DFunLike.congr_fun
    ((leaf_metric h).scalarGradient_pairing _ (mem_univ y)) v).symm

theorem dP_eq {φ : Ambient → ℝ} (hφ : Smooth F w s φ) (y : Plane) :
    F.dP g w φ (φX y) =
      F.push w s y (Chart.scalarGradient (field γ) (φ ∘ φX) y) := by
  rw [← foot_dP h hφ,Phase.dP,push_foot h y _ (project_tangent h y _)]

theorem dP_component {φ : Ambient → ℝ} (hφ : Smooth F w s φ) (y : Plane) (i : Fin 3) :
    F.dP g w φ (φX y) i =
      ∑ j : Fin 2, F.push w s y (axis j) i *
        ∑ k : Fin 2, (γ y)⁻¹ j k * fderiv ℝ (φ ∘ φX) y (axis k) := by
  rw [dP_eq h hφ]
  let L : Plane →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (F.push w s y)
  change L (Chart.scalarGradient (field γ) (φ ∘ φX) y) = _
  rw [← sum_coord_axis (Chart.scalarGradient _ _ _),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,StripParabolic.component (leaf_metric h),mul_comm]
  rfl

end Curvature.Initial.HorizontalDerivatives
