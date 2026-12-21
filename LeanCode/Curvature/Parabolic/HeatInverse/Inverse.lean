import Curvature.Parabolic.HeatInverse.Estimate
import Curvature.Parabolic.HeatInverse.Volterra
import Curvature.Parabolic.EnergySpace.Complete
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed range and the unshifted heat inverse

In `sc:parabolic:heat-inverse`, the a priori estimate makes the range closed. The finite-band
solutions place every projected forcing in that range. Strong
convergence in time and space therefore gives surjectivity.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse.Model
open Energy (Square path velocity)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

def operator (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y) (A : Z →L[𝕜] X) :
    Energy.zero hT i j →L[𝕜] Square T X := by
  let L : Energy.zero hT i j →ₗ[𝕜] Square T X := {
    toFun := fun u => forcing u A
    map_add' := by
      intro u v
      change velocity u.val + velocity v.val + A.compLpL 2 _ (Energy.lift u.val + Energy.lift v.val) = _
      rw [map_add,add_add_add_comm]
      rfl
    map_smul' := by
      intro c u
      change c • velocity u.val + A.compLpL 2 _ (c • Energy.lift u.val) = c • _
      rw [map_smul]
      exact (smul_add c _ _).symm }
  refine L.mkContinuous (1+‖A‖) fun u => ?_
  have hn := Energy.norm_eq u.val
  change ‖u‖ = _ at hn
  have hv : ‖velocity u.val‖ ≤ ‖u‖ := by
    linarith [norm_nonneg (path u.val),norm_nonneg (Energy.lift u.val)]
  have hl : ‖Energy.lift u.val‖ ≤ ‖u‖ := by
    linarith [norm_nonneg (path u.val),norm_nonneg (velocity u.val)]
  rw [add_mul,one_mul]
  exact (norm_add_le (velocity u.val) (applied u A)).trans (add_le_add hv
    ((A.norm_compLp_le (Energy.lift u.val)).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))))

variable {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X} (M : Model i j A)
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    (hT : 0 < T) (ht : T ≤ 4)

include M ht in
theorem bijective : Function.Bijective (operator hT i j A) := by
  let L := operator hT i j A
  have hh : AntilipschitzWith (9:ℝ≥0) L :=
    L.antilipschitz_of_bound (fun u => by simpa only [NNReal.coe_ofNat] using! M.estimate u ht)
  refine ⟨hh.injective,fun f => ?_⟩
  have hc : IsClosed (range L) := hh.isClosed_range L.uniformContinuous
  exact hc.mem_of_tendsto (M.projection_tendsto hT f)
    (.of_forall fun n => M.band hT n f)

include M ht in
def equivalence : Energy.zero hT i j ≃L[𝕜] Square T X :=
  ContinuousLinearEquiv.ofBijective (operator hT i j A)
    (LinearMap.ker_eq_bot.mpr (M.bijective hT ht).1)
    (LinearMap.range_eq_top.mpr (M.bijective hT ht).2)

def inverse (M : Model i j A) (hT : 0 < T) (ht : T ≤ 4) :
    Square T X →L[𝕜] Energy.zero hT i j := (M.equivalence hT ht).symm.toContinuousLinearMap

theorem solve (f : Square T X) :
    forcing (M.inverse hT ht f) A = f := (M.equivalence hT ht).apply_symm_apply f

theorem uniqueness (f : Square T X) (w : Energy.zero hT i j) (hw : forcing w A = f) :
    w = M.inverse hT ht f :=
  (M.bijective hT ht).1 (hw.trans (M.solve hT ht f).symm)

theorem norm_inverse (f : Square T X) : ‖M.inverse hT ht f‖ ≤ 9 * ‖f‖ := by
  have hh := M.estimate (M.inverse hT ht f) ht
  rwa [M.solve] at hh

theorem opNorm_inverse : ‖M.inverse hT ht‖ ≤ 9 :=
  (M.inverse hT ht).opNorm_le_bound (by norm_num) (M.norm_inverse hT ht)

end Curvature.Parabolic.HeatInverse.Model
