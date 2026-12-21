import Curvature.Parabolic.Graph.CoefficientMap.Compact
import Curvature.Parabolic.Coefficients.Basic

/-!
# Substitution of an ambient jet into the coefficient map

The independent jet variables are ordered as time, horizontal
point, height correction, and the two slopes. Only the sum of
time and height correction enters the ambient point.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient
set_option synthInstance.maxSize 512

open RicciCoordinates (grad)
open Sobolev (axis)

abbrev Source := Coefficients.Domain

def position : Source →L[ℝ] Ambient :=
  pointMap ∘L (((ContinuousLinearMap.fst ℝ Plane Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (Plane × Ambient))).prod
    (ContinuousLinearMap.fst ℝ ℝ (Plane × Ambient) +
      (EuclideanSpace.proj (0 : Fin 3)).comp
        ((ContinuousLinearMap.snd ℝ Plane Ambient).comp
          (ContinuousLinearMap.snd ℝ ℝ (Plane × Ambient)))))

def direction : Source →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun w := Coefficients.slope w.2.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem position_apply (w : Source) : position w = point w.2.1 (w.1 + w.2.2 0) := rfl

theorem direction_apply (w : Source) (i : Fin 2) : direction w i = w.2.2 i.succ := rfl

theorem direction_bound (w : Source) : ‖direction w‖ ≤ ‖w.2.2‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

def fields (g k : Field) (i : Slot) (x : Ambient) : RicciCoordinates.Mat 3 :=
  Sum.elim (fun a => grad g x a) ![g x,k x] i

def J (g k : Field) (w : Source) : Input :=
  WithLp.toLp 1 (WithLp.toLp 1 (fun i => project 3 (fields g k i (position w))),direction w)

variable {g k : Field} {R : ℝ} (h : Data R g k)

theorem direction_J (g k : Field) (w : Source) : P (J g k w) = direction w := rfl

theorem J_smooth (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (J g k) := by
  have hh (i : Slot) : ContDiff ℝ ∞ (fields g k i) := by
    rcases i with a|b
    · exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
    · fin_cases b
      · exact hg
      · exact hk
  exact (WithLp.prodContinuousLinearEquiv 1 ℝ Matrices Plane).symm.contDiff.comp
    (((contDiff_piLp 1).mpr fun i => (project 3).contDiff.comp
      ((hh i).comp position.contDiff)).prodMk direction.contDiff)

include h

theorem matrix_J (i : Slot) (w : Source) :
    matrix i (J g k w) = fields g k i (position w) := by
  apply project_eq
  rcases i with a|b
  · exact h.grad_symm _ a
  · fin_cases b
    · exact h.metric_symm _
    · exact h.symm _

theorem G_J (w : Source) : G (J g k w) = g (position w) := matrix_J h (.inr 0) w
theorem K_J (w : Source) : K (J g k w) = k (position w) := matrix_J h (.inr 1) w
theorem D_J (w : Source) : D (J g k w) = grad g (position w) :=
  funext fun i => matrix_J h (.inl i) w

theorem J_mem (w : Source) : J g k w ∈ V := by
  apply mem_of_positive
  rw [G_J h]
  exact h.positive _

theorem substitution (w : Source) :
    (coeff (J g k w)).fst.val = (gamma (g (position w)) (direction w))⁻¹ - 1 ∧
    (coeff (J g k w)).snd =
      B (g (position w)) (grad g (position w)) (k (position w)) (direction w) - 1 := by
  simpa only [gram,G_J h,K_J h,D_J h,direction_J] using coeff_apply (J_mem h w)

theorem composition_smooth : ContDiff ℝ ∞ (coeff ∘ J g k) :=
  contDiffOn_univ.mp (coeff_smooth.comp (J_smooth h.metric h.tensor).contDiffOn
    (fun x _ => J_mem h x))

end Curvature.Parabolic.Graph.Coefficient
