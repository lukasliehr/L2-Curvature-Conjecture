import Curvature.Graph.SmoothMap.Domination

/-!
# Bounded evaluation of a variable linear form on a chart jet

The direction in the jet variables enters through a continuous
linear map. Applying this same map at every derivative order gives
a convenient operator-valued expression for the Taylor coefficient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
namespace Input
variable (j : Input P β E C)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem eval_mem (a : P.Arrays β (Jet →L[ℝ] G)) (h : E) :
    P.Mem β 2 (fun x => repr a x (j.e h x)) ∧
    P.size β 2 (fun x => repr a x (j.e h x)) ≤ ENNReal.ofReal (C * ‖h‖) * P.size β 2 (repr a) := by
  refine dominated (clm_measurable (repr_measure a)
    ((j.e_cont h).aestronglyMeasurable P.D.isOpen.measurableSet)) (repr_mem a) ?_
  filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet] with x hx
  rw [mul_comm (C * ‖h‖)]
  exact (repr a x).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_left (j.e_bound h _ hx) (norm_nonneg _))

def evalAt (a : P.Arrays β (Jet →L[ℝ] G)) (h : E) : P.Arrays β G :=
  Patch.ofMem (j.eval_mem a h).1

theorem evalAt_ae (a : P.Arrays β (Jet →L[ℝ] G)) (h : E) :
    repr (j.evalAt a h) =ᵐ[P.μ] fun x => repr a x (j.e h x) :=
  Patch.ofMem_ae (j.eval_mem a h).1

theorem evalAt_bound (a : P.Arrays β (Jet →L[ℝ] G)) (h : E) :
    ‖j.evalAt a h‖ ≤ C * ‖a‖ * ‖h‖ := by
  have hc := j.nonneg
  have he := (j.eval_mem a h).2
  rw [← repr_enorm,← Patch.enorm_eq _ (j.evalAt_ae a h)] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm,mul_right_comm,
    ENNReal.ofReal_mul (by positivity),ofReal_norm]
  exact he

def evalLinear : P.Arrays β (Jet →L[ℝ] G) →ₗ[ℝ] E →ₗ[ℝ] P.Arrays β G where
  toFun a := {
    toFun := j.evalAt a
    map_add' u v := by
      refine represented_unique ((j.evalAt_ae a _).trans (EventuallyEq.trans ?_ (repr_add _ _).symm))
      filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet,j.evalAt_ae a u,j.evalAt_ae a v]
        with x hx hu hv
      rw [j.e_add u v hx,Pi.add_apply,map_add,Pi.add_apply,hu,hv]
    map_smul' t u := by
      refine represented_unique ((j.evalAt_ae a _).trans (EventuallyEq.trans ?_ (repr_smul _ _).symm))
      filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet,j.evalAt_ae a u] with x hx hu
      rw [j.e_smul t u hx,Pi.smul_apply,map_smul,Pi.smul_apply,hu,RingHom.id_apply] }
  map_add' a b := by
    apply LinearMap.ext
    intro h
    change j.evalAt (a+b) h = j.evalAt a h + j.evalAt b h
    refine represented_unique ((j.evalAt_ae _ _).trans (EventuallyEq.trans ?_ (repr_add _ _).symm))
    filter_upwards [repr_add a b,j.evalAt_ae a h,j.evalAt_ae b h] with x hx ha hb
    simp only [hx,Pi.add_apply,add_apply,ha,hb]
  map_smul' t a := by
    apply LinearMap.ext
    intro h
    change j.evalAt (t • a) h = t • j.evalAt a h
    refine represented_unique ((j.evalAt_ae _ _).trans (EventuallyEq.trans ?_ (repr_smul _ _).symm))
    filter_upwards [repr_smul t a,j.evalAt_ae a h] with x hx ha
    simp only [hx,Pi.smul_apply,smul_apply,ha]

def eval : P.Arrays β (Jet →L[ℝ] G) →L[ℝ] E →L[ℝ] P.Arrays β G :=
  (j.evalLinear (G := G)).mkContinuous₂ C (j.evalAt_bound (G := G))

theorem eval_bound (a : P.Arrays β (Jet →L[ℝ] G)) :
    ‖j.eval a‖ ≤ C * ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg j.nonneg (norm_nonneg _)) (j.evalAt_bound a)

def promote : (E →L[ℝ] P.Arrays β (Jet →L[ℝ] G)) →L[ℝ] E →L[ℝ] E →L[ℝ] P.Arrays β G :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E (P.Arrays β G)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E _ _ j.eval)

theorem promote_bound (a : E →L[ℝ] P.Arrays β (Jet →L[ℝ] G)) : ‖j.promote a‖ ≤ C * ‖a‖ := by
  change ‖((j.eval (G := G)).comp a).flip‖ ≤ _
  rw [ContinuousLinearMap.opNorm_flip]
  refine ((j.eval (G := G)).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ContinuousLinearMap.opNorm_le_bound _ j.nonneg j.eval_bound

theorem promote_ae (a : E →L[ℝ] P.Arrays β (Jet →L[ℝ] G)) (h v : E) :
    repr (j.promote a h v) =ᵐ[P.μ] fun x => repr (a v) x (j.e h x) :=
  j.evalAt_ae _ _

end Input
end Curvature.Graph.SmoothMap
