import Curvature.Parabolic.HeatInverse.Volterra.Primitive
import Curvature.Optical.Volterra

/-!
# A bounded evolution with square-integrable data

For `sc:parabolic:heat-inverse`, apply the continuous-path inverse of
the Volterra operator to the primitive of the forcing. No continuous
representative of the forcing itself is required.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Parabolic.HeatInverse.Volterra

open Energy (Times Square start primitive primitive_continuous)
open Optical (volterraEquiv volterraEquiv_apply volterraOperator_apply)
open CurveIntegral (extend)

variable {T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem equation (hT : 0 < T) (B : X →L[ℝ] X) (u : C(Times T,X)) (t : Times T) :
    volterraEquiv (start hT) (ContinuousMap.const (Times T) (-B)) u t =
      u t + ∫ r in Ioo 0 t.val, B (extend hT.le u r) := by
  rw [volterraEquiv_apply,ContinuousMap.sub_apply,volterraOperator_apply]
  change u t - (∫ r in (0:ℝ)..t.val, -B (extend hT.le u r)) = _
  rw [intervalIntegral.integral_of_le t.property.1,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_neg,sub_neg_eq_add]

theorem solve (hT : 0 < T) (B : X →L[ℝ] X) (g : Square T X) :
    ∃! u : C(Times T,X), ∀ t : Times T,
      u t = primitive g t - ∫ r in Ioo 0 t.val, B (extend hT.le u r) := by
  let V := volterraEquiv (start hT) (ContinuousMap.const (Times T) (-B))
  let p : C(Times T,X) := ⟨primitive g,primitive_continuous hT g⟩
  have hh (u : C(Times T,X)) : V u = p ↔ ∀ t : Times T,
      u t = primitive g t - ∫ r in Ioo 0 t.val, B (extend hT.le u r) := by
    constructor
    · intro he t
      rw [eq_sub_iff_add_eq,← equation hT B u t]
      exact DFunLike.congr_fun he t
    · intro he
      refine ContinuousMap.ext fun t => ?_
      exact (equation hT B u t).trans (eq_sub_iff_add_eq.mp (he t))
  exact ⟨V.symm p,(hh _).mp (V.apply_symm_apply _),
    fun u hu => V.injective (((hh u).mpr hu).trans (V.apply_symm_apply _).symm)⟩

end Curvature.Parabolic.HeatInverse.Volterra
