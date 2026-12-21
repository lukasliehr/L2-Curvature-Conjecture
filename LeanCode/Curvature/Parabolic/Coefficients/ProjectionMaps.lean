import Curvature.Parabolic.HeatInverse.Prefix

/-!
# Continuous linear projections from the zero-trace space

The three fields carry the sum norm. Apply the projection bounds
before specializing the field spaces in `sc:parabolic:geometric-reduction`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square path lift velocity)

variable {T : ℝ} {hT : 0 < T} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {i : Y →L[ℝ] X} {j : Z →L[ℝ] Y}

theorem path_project_bound (w : Energy.zero hT i j) : ‖path w.val‖ ≤ ‖w‖ := by
  change _ ≤ ‖w.val‖
  rw [Energy.norm_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem lift_project_bound (w : Energy.zero hT i j) : ‖lift w.val‖ ≤ ‖w‖ := by
  change _ ≤ ‖w.val‖
  rw [Energy.norm_eq]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem path_project_small (w : Energy.zero hT i j) (t : Times T) :
    ‖i (path w.val t)‖ ≤ √T * ‖w‖ := by
  refine ((HeatInverse.zero_trace w).2 t).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  change _ ≤ ‖w.val‖
  rw [Energy.norm_eq]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))

def pathProject : Energy.zero hT i j →L[ℝ] C(Times T,Y) :=
  LinearMap.mkContinuous
    { toFun := fun w => path w.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun w => (path_project_bound w).trans_eq (one_mul _).symm

def liftProject : Energy.zero hT i j →L[ℝ] Square T Z :=
  LinearMap.mkContinuous
    { toFun := fun w => lift w.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun w => (lift_project_bound w).trans_eq (one_mul _).symm

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def pathMap (hT : 0 < T) (i : Y →L[ℝ] X) (j : Z →L[ℝ] Y) (L : Y →L[ℝ] U) :
    Energy.zero hT i j →L[ℝ] C(Times T,U) :=
  (L.compLeftContinuous ℝ (Times T)).comp pathProject

def liftMap (hT : 0 < T) (i : Y →L[ℝ] X) (j : Z →L[ℝ] Y) (L : Z →L[ℝ] V) :
    Energy.zero hT i j →L[ℝ] Square T V :=
  (L.compLpL 2 (μ T)).comp liftProject

variable {L : Y →L[ℝ] U} {M : Z →L[ℝ] V}

theorem pathMap_apply (w : Energy.zero hT i j) (t : Times T) :
    pathMap hT i j L w t = L (path w.val t) := rfl

theorem liftMap_ae (w : Energy.zero hT i j) :
    ∀ᵐ t ∂μ T, liftMap hT i j M w t = M (lift w.val t) :=
  M.coeFn_compLpL (lift w.val)

theorem maps_compatible {R : V →L[ℝ] U} (hc : ∀ z, R (M z) = L (j z))
    (w : Energy.zero hT i j) :
    ∀ᵐ t ∂μ T, ∀ ht : t ∈ Icc 0 T, R (liftMap hT i j M w t) = pathMap hT i j L w ⟨t,ht⟩ := by
  filter_upwards [liftMap_ae (M := M) w,Energy.compatibility w.val] with t hl hp ht
  rw [hl,hc,hp ht,pathMap_apply]

theorem pathMap_bound (hL : ∀ y, ‖L y‖ ≤ ‖y‖) (w : Energy.zero hT i j) (t : Times T) :
    ‖pathMap hT i j L w t‖ ≤ ‖w‖ :=
  (hL _).trans (((path w.val).norm_coe_le_norm t).trans (path_project_bound w))

theorem liftMap_bound (hM : ∀ z, ‖M z‖ ≤ ‖z‖) (w : Energy.zero hT i j) :
    ‖liftMap hT i j M w‖ ≤ ‖w‖ := by
  refine le_trans ?_ (lift_project_bound w)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [liftMap_ae (M := M) w] with t ht
  rw [ht]
  exact hM _

theorem pathMap_small {R : U →L[ℝ] X} (hc : ∀ y, R (L y) = i y)
    (w : Energy.zero hT i j) (t : Times T) :
    ‖R (pathMap hT i j L w t)‖ ≤ √T * ‖w‖ := by
  rw [pathMap_apply,hc]
  exact path_project_small w t

end Curvature.Parabolic.Coefficients
