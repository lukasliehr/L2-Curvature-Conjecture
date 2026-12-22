import Curvature.Initial.PlanarMultipliers.Basic

/-!
# Lifting a bounded planar multiplier from the compact core

The L² operator fixes the representative of every positive-order
extension. Construct the test-domain linear map by injectivity of
the physical realization, then extend the norm bound by density.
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

open Sharp.Fractional (mulOp mul_ae)

variable {m : Field} {K b : ℝ} (hm : MemLp m ⊤ volume)

theorem product_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Plane → E} {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2]
    (hp : MemLp m p volume) (hq : MemLp f q volume) :
    lpNorm (m • f) 2 volume ≤ lpNorm m p volume * lpNorm f q volume := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hp.2.ne hq.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (r := 2) hq.1 hp.1)
  rwa [ENNReal.toReal_mul,toReal_eLpNorm hp.1,toReal_eLpNorm hq.1,
    toReal_eLpNorm (hp.1.smul hq.1)] at he

theorem base_bound (u : L2) : ‖mulOp hm u‖ ≤ lpNorm m ⊤ volume * ‖u‖ := by
  have he := product_lp hm (Lp.memLp u)
  rw [Lp.norm_def,eLpNorm_congr_ae (mul_ae hm u),Lp.norm_def,
    toReal_eLpNorm (Lp.memLp u).1]
  rw [← toReal_eLpNorm (hm.1.smul (Lp.memLp u).1)] at he
  exact he

theorem Action.physical_eq (A : Action m b K) (hb : 0 ≤ b) (u : Horizontal b) :
    Hs.physical hb (A.op u) = mulOp hm (Hs.physical hb u) := by
  have hu : Represents (⇑(Hs.physical hb u)) u := represents hb .rfl
  exact Lp.ext ((physical hb (A.positive hb hu)).trans (mul_ae hm _).symm)

theorem lift_action (hb : 0 ≤ b) (hK : 0 ≤ K) (T : Horizontal b →ₗ[ℂ] Horizontal b)
    (hT : ∀ u, ‖T u‖ ≤ K * ‖u‖)
    (he : ∀ u, Hs.physical hb (T u) = mulOp hm (Hs.physical hb u)) :
    Nonempty (Action m b K) := by
  refine ⟨T.mkContinuous K hT,T.mkContinuous_norm_le hK hT,?_⟩
  intro f u _ hu
  apply represents hb
  change ⇑(Hs.physical hb (T u)) =ᵐ[volume] _
  rw [he]
  filter_upwards [mul_ae hm (Hs.physical hb u),physical hb hu] with x hx hx'
  rw [hx,hx',Pi.mul_apply]

include hm in
theorem extend (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h : ∀ φ : Core, ∃ v : Horizontal b,
      Represents (fun y => m y * φ y) v ∧ ‖v‖ ≤ K * ‖testMap b φ‖) :
    Nonempty (Action m b K) := by
  choose v hv hv' using h
  have he (φ : Core) :
      Hs.physical hb (v φ) = mulOp hm (Hs.physical hb (testMap b φ)) := by
    apply Lp.ext
    filter_upwards [physical hb (hv φ),physical hb (core_rep b φ),
      mul_ae hm (Hs.physical hb (testMap b φ))] with x ha hb' hc
    exact ha.trans (hc.trans (congrArg (m x * ·) hb')).symm
  let T : Core →ₗ[ℂ] Horizontal b := {
    toFun := v
    map_add' φ ψ := Hs.physical_injective hb (by rw [he,map_add,map_add,map_add,map_add,he,he])
    map_smul' c φ := Hs.physical_injective hb (by
      rw [he,map_smul,map_smul,map_smul,RingHom.id_apply,map_smul,he]) }
  let S := T.extendOfNorm (testMap b)
  have hn : ‖S‖ ≤ K := LinearMap.opNorm_extendOfNorm_le (dense b) hK hv'
  have hs : (fun u => Hs.physical hb (S u)) = fun u => mulOp hm (Hs.physical hb u) := by
    refine (dense b).equalizer ((Hs.physical hb).continuous.comp S.continuous)
      ((mulOp hm).continuous.comp (Hs.physical hb).continuous) ?_
    funext φ
    change Hs.physical hb (T.extendOfNorm (testMap b) (testMap b φ)) = _
    rw [LinearMap.extendOfNorm_eq (dense b) ⟨K,hv'⟩ φ]
    exact he φ
  exact lift_action hm hb hK S.toLinearMap (S.le_of_opNorm_le hn) (congrFun hs)

end Curvature.Initial.PlanarMultipliers
