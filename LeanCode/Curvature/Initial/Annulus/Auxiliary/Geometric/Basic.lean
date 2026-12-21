import Curvature.Initial.Annulus.Auxiliary.Basic
import Curvature.Parabolic.Continuation.Setting
import Curvature.Geometry.RicciCoordinates
import Curvature.Calculus.MatrixBounds

/-!
# Cartesian majorants for the auxiliary fields

For `st:initial-defects:aux`, use one first-order length, one
second-order length, and the square of the first-order length.
The ellipticity constants are numerical and uniform in the data.
-/

open Filter MeasureTheory Metric Set
open Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open RicciCoordinates (Mat grad hess part entry_le)
open Sobolev (axis)

def first (g k : Field) (x : Ambient) : ℝ := ‖k x‖ + ∑ i, ‖part i g x‖

def second (g k : Field) (x : Ambient) : ℝ :=
  (∑ i, ‖part i k x‖) + ∑ i, ∑ j, ‖part i (part j g) x‖

def majorant (g k : Field) (x : Ambient) : ℝ := first g k x + second g k x + first g k x * first g k x

variable {g k : Field} {x : Ambient}

theorem first_nonneg (g k : Field) (x : Ambient) : 0 ≤ first g k x := by unfold first; positivity
theorem second_nonneg (g k : Field) (x : Ambient) : 0 ≤ second g k x := by unfold second; positivity
theorem nonneg (g k : Field) (x : Ambient) : 0 ≤ majorant g k x :=
  add_nonneg (add_nonneg (first_nonneg ..) (second_nonneg ..)) (mul_self_nonneg _)

theorem tensor_le (g k : Field) (x : Ambient) (i j : Fin 3) : |k x i j| ≤ first g k x :=
  (entry_le _ _ _).trans (le_add_of_nonneg_right (by positivity))

theorem grad_le (g k : Field) (x : Ambient) (i j a : Fin 3) :
    |grad g x i j a| ≤ first g k x :=
  (entry_le (part i g x) j a).trans ((Finset.single_le_sum (f := fun b => ‖part b g x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem tensor_grad_le (g k : Field) (x : Ambient) (i j a : Fin 3) :
    |grad k x i j a| ≤ second g k x :=
  (entry_le (part i k x) j a).trans ((Finset.single_le_sum (f := fun b => ‖part b k x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (by positivity)))

theorem hess_le (g k : Field) (x : Ambient) (i j a b : Fin 3) :
    |hess g x i j a b| ≤ second g k x :=
  (entry_le (part i (part j g) x) a b).trans ((Finset.single_le_sum
    (f := fun c => ‖part i (part c g) x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun d => ∑ c, ‖part d (part c g) x‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))))

theorem sum3 {f : Fin 3 → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ 3*M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

variable (h : Data 1 (1/2) 2 g k)
include h

theorem patch : Einstein.ConstraintFields.Patch univ g k :=
  ⟨isOpen_univ,fun i j => RicciCoordinates.coord_regular h.metric.contDiffOn i j,
    fun i j => RicciCoordinates.coord_regular h.tensor.contDiffOn i j,
    fun x _ => h.positive x,fun x _ => h.symm x⟩

theorem bounds (x v : Ambient) :
    (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ 2 * ‖v‖^2 := by
  rw [← Parabolic.Graph.form_dot]
  exact h.bounds x v

theorem inverse_bounds (x v : Ambient) :
    (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (g x)⁻¹ *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ (g x)⁻¹ *ᵥ v.ofLp ≤ 2 * ‖v‖^2 := by
  have hh := (positive_matrix_bounds (h.metric_symm x) (by norm_num) (by norm_num) (bounds h x)).2.2 v
  norm_num at hh ⊢
  exact hh

theorem inverse_le (x : Ambient) (i j : Fin 3) : |(g x)⁻¹ i j| ≤ 4 := by
  have hh := (MatrixBounds.elliptic (h.metric_symm x).inv (by norm_num) (by norm_num)
    (inverse_bounds h x)).1
  refine (entry_le _ _ _).trans (hh.trans ?_)
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem frame_le (x : Ambient) (i : Fin 3) : ‖Continuity.frame (g x) i‖ ≤ 2 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (Continuity.invRoot_pos (h.positive x)).isHermitian
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Continuity.frame,← gram_matrix_form,hs.eq,← sq,Continuity.invRoot_sq (h.positive x)]
  refine (inverse_bounds h x (axis i)).2.trans ?_
  norm_num [axis]

theorem volume_bound : Continuity.dV g ≤ (4:ℝ≥0∞) • volume := by
  rw [Continuity.dV,← withDensity_const]
  refine withDensity_mono (.of_forall fun x => ?_)
  have hh := (positive_matrix_bounds (h.metric_symm x) (by norm_num) (by norm_num)
    (bounds h x)).2.1.2
  have h₄ : √(g x).det ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hh.trans (by norm_num)⟩
  exact (ENNReal.ofReal_le_ofReal h₄).trans_eq (by norm_num)

end Curvature.Initial.Annulus.Auxiliary.Geometric
