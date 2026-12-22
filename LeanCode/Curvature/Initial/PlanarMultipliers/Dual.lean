import Curvature.Initial.PlanarMultipliers.Basic

/-!
# Negative planar orders

Take the transpose in the bilinear pairing, so the coefficient
remains m. On ordinary L² inputs the pairing is absolutely
integrable and recovers the classical product.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sobolev.Hs (bilinearDuality)
variable {m f : Field} {K b : ℝ}

theorem dual_integral (hb : 0 ≤ b) {u : Horizontal (-b)}
    (hf : MemLp f 2 volume) (hu : Represents f u) (v : Horizontal b) :
    bilinearDuality b 2 u v = ∫ y, Hs.physical hb v y * f y := by
  let G := hf.star.toLp (star f)
  let F (z : Horizontal b) := ⟪G,Hs.physical hb z⟫_ℂ
  have he (z : Horizontal b) : F z = ∫ y, Hs.physical hb z y * f y := by
    rw [show F z = _ from L2.inner_def G (Hs.physical hb z)]
    apply integral_congr_ae
    filter_upwards [hf.star.coeFn_toLp] with y hy
    rw [RCLike.inner_apply]
    change _ * star (G y) = _
    rw [show G y = star (f y) from hy,star_star]
  have hc : Continuous F := continuous_const.inner (Hs.physical hb).continuous
  have h : ⇑(bilinearDuality b 2 u) = F := by
    refine (dense b).equalizer (bilinearDuality b 2 u).continuous hc ?_
    funext φ
    rw [Function.comp_apply,Function.comp_apply,he]
    change bilinearDuality b 2 u (Hs.ofSchwartz b (schwartz φ)) = _
    rw [Hs.bilinearDuality_action,hu.action]
    exact integral_congr_ae ((physical hb (core_rep b φ)).symm.mono fun y hy =>
      congrArg (· * f y) hy)
  exact (congrFun h v).trans (he v)

namespace Action
variable (A : Action m b K)

def transpose : Horizontal (-b) →ₗ[ℂ] Horizontal (-b) where
  toFun u := (bilinearDuality b 2).symm ((bilinearDuality b 2 u).comp A.op)
  map_add' u v := by
    rw [map_add,ContinuousLinearMap.add_comp,map_add]
  map_smul' c u := by
    rw [map_smul,ContinuousLinearMap.smul_comp,map_smul,RingHom.id_apply]

theorem dual (u : Horizontal (-b)) (v : Horizontal b) :
    bilinearDuality b 2 (A.transpose u) v = bilinearDuality b 2 u (A.op v) := by
  change bilinearDuality b 2 ((bilinearDuality b 2).symm _) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem transpose_bound (u : Horizontal (-b)) : ‖A.transpose u‖ ≤ K * ‖u‖ := by
  change ‖(bilinearDuality b 2).symm ((bilinearDuality b 2 u).comp A.op)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,mul_comm]
  exact ((bilinearDuality b 2 u).opNorm_comp_le A.op).trans
    (mul_le_mul (LinearIsometryEquiv.norm_map _ u).le A.bound (norm_nonneg _) (norm_nonneg _))

include A in
theorem negative (hm : MemLp m ⊤ volume) (hb : 0 ≤ b) :
    Nonempty (Action m (-b) K) := by
  refine ⟨A.transpose.mkContinuous K A.transpose_bound,
    A.transpose.mkContinuous_norm_le ((norm_nonneg _).trans A.bound) A.transpose_bound,?_⟩
  intro f u hf hu
  have hm' : MemLp (m * f) 2 volume := hf.mul hm
  refine ⟨hm'.locallyIntegrable (by norm_num),Subtype.ext (funext fun φ => ?_)⟩
  rw [complexInjection_apply,L1Loc.injection_ofFunction,← Hs.bilinearDuality_action]
  change bilinearDuality b 2 (A.transpose u) (testMap b φ) = _
  rw [A.dual,dual_integral hb hf hu]
  apply integral_congr_ae
  filter_upwards [physical hb (A.test φ)] with y hy
  rw [hy,Pi.mul_apply]
  change m y * φ y * f y = φ y * (m y * f y)
  ring

end Action

end Curvature.Initial.PlanarMultipliers
