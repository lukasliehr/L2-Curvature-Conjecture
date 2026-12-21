import Curvature.Parabolic.EnergySpace
import Curvature.Parabolic.HeatInverse.Inverse
import Curvature.Parabolic.HeatInverse.Fourier

/-!
# The unshifted heat inverse on scalar Sobolev spaces

Corollary `sc:parabolic:heat-inverse`. The real and complex inverses
are continuous linear maps into the exact zero-trace energy space,
with norm at most nine. The primitive bound `HeatInverse.zero_trace`
applies also to longer time intervals.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Energy (Square)
open Sobolev (Hs)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

private theorem negative {T : ℝ} {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (A : Z →L[𝕜] X) (w : Square T Z) :
    (-A).compLpL 2 _ w = -A.compLpL 2 _ w := by
  apply Lp.ext
  filter_upwards [(-A).coeFn_compLpL w,A.coeFn_compLpL w,Lp.coeFn_neg (A.compLpL 2 _ w)]
    with r h₁ h₂ h₃
  rw [h₁,h₃,Pi.neg_apply,h₂]
  rfl

private theorem negative_iff {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {hT : 0 < T}
    (A : Z →L[𝕜] X) (w : Energy.zero hT i j) (f : Square T X) :
    Energy.velocity w.val - A.compLpL 2 _ (Energy.lift w.val) = f ↔
      Model.forcing w (-A) = f := by
  rw [Model.forcing,Model.applied,negative,sub_eq_add_neg]

local instance (priority := high) normedZero {T : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hT : 0 < T) (i : Y →L[ℝ] X) (j : Z →L[ℝ] Y) :
    NormedSpace ℝ (Energy.zero hT i j) := by infer_instance

variable {T : ℝ} (hT : 0 < T) (ht : T ≤ 4) (s : ℝ) (d : ℕ)

include ht in
def complex : Square T (Hs s d ℂ) →L[ℂ] Energy.complexZero hT s d :=
  (complexModel s d).inverse hT ht

include ht in
def real : Square T (Hs.realSpace s d ℝ) →L[ℝ] Energy.realZero hT s d :=
  (realModel s d).inverse hT ht

private theorem complex_iff (w : Energy.complexZero hT s d) (f : Square T (Hs s d ℂ)) :
    Energy.complexEquation w.val f ↔ Model.forcing w (-(laplace s d ℂ)) = f :=
  negative_iff (laplace s d ℂ) w f

private theorem real_iff (w : Energy.realZero hT s d) (f : Square T (Hs.realSpace s d ℝ)) :
    Energy.realEquation w.val f ↔ Model.forcing w (-(realLaplace s d ℝ)) = f :=
  negative_iff (realLaplace s d ℝ) w f

theorem complex_inverse (f : Square T (Hs s d ℂ)) :
    Energy.complexEquation (complex hT ht s d f).val f ∧
    (∀ w : Energy.complexZero hT s d, Energy.complexEquation w.val f → w = complex hT ht s d f) ∧
    ‖complex hT ht s d f‖ ≤ 9 * ‖f‖ :=
  ⟨(complex_iff hT s d _ f).mpr ((complexModel s d).solve hT ht f),
    fun w hw => (complexModel s d).uniqueness hT ht f w ((complex_iff hT s d w f).mp hw),
    (complexModel s d).norm_inverse hT ht f⟩

theorem real_inverse (f : Square T (Hs.realSpace s d ℝ)) :
    Energy.realEquation (real hT ht s d f).val f ∧
    (∀ w : Energy.realZero hT s d, Energy.realEquation w.val f → w = real hT ht s d f) ∧
    ‖real hT ht s d f‖ ≤ 9 * ‖f‖ :=
  ⟨(real_iff hT s d _ f).mpr ((realModel s d).solve hT ht f),
    fun w hw => (realModel s d).uniqueness hT ht f w ((real_iff hT s d w f).mp hw),
    (realModel s d).norm_inverse hT ht f⟩

theorem norm_bounds :
    ‖complex hT ht s d‖ ≤ 9 ∧ ‖real hT ht s d‖ ≤ 9 ∧
    (9:ℝ) ≤ 12 ∧ (12:ℝ) ≤ 6*Real.exp 1 := by
  refine ⟨(complexModel s d).opNorm_inverse hT ht,(realModel s d).opNorm_inverse hT ht,
    by norm_num,?_⟩
  linarith [Real.add_one_le_exp (1:ℝ)]

end Curvature.Parabolic.HeatInverse
